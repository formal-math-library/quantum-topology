import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.VerticalAssoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.VerticalUnit
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCornerBordism

/-!
# Associativity and units of vertical composition with signatures

The corrections of an iterated composite add up on each component to those of the other
bracketing, by the identity for the Maslov index of a Lagrangian relation. An identity cylinder
with signature zero adds nothing, and cylinders with signatures add them.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y : ClosedOrientedManifold 1}

/-- A Lagrangian relation carries Lagrangians of its target back to Lagrangians. -/
theorem IsLagrangian.relationPreimage {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {b : LinearMap.BilinForm ℝ V} {b' : LinearMap.BilinForm ℝ W} {N : Submodule ℝ (V × W)}
    (hb : b.IsAlt) (hb' : b'.IsAlt) (hn : b.Nondegenerate) (hn' : b'.Nondegenerate)
    (hN : IsLagrangian (relationForm b b') N) {L : Submodule ℝ W} (hL : IsLagrangian b' L) :
    IsLagrangian b (Canon.relationPreimage N L) := by
  convert IsLagrangian.relationImage hb' hb hn' hn hN.swap hL using 1
  ext v
  simp [mem_relationImage, mem_relationPreimage]

namespace SignatureCornerBordism

variable {A B C D : SignatureBordism X Y}

theorem isEquivalent_of_via {M M' : SignatureCornerBordism A B}
    {f : ConnectedComponents M.bordism.carrier → ConnectedComponents M'.bordism.carrier}
    (h : CornerBordism.IsEquivalentVia M.bordism M'.bordism f)
    (hf : ∀ c, M'.signature (f c) = M.signature c) : IsEquivalent M M' :=
  h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun p ↦ by rw [h.2.2.2.2.2 p, hf]⟩

/-- Indices on disjoint unions of components, labelled by a map to a discrete space, add up. -/
theorem sum_maslovIndex_supportedClasses {W : Bordism X Y} {π : Type} [TopologicalSpace π]
    [DiscreteTopology π] (f : C(W.carrier, π)) {L L' L'' : Submodule ℝ W.interiorCohomology}
    (h : ∀ c, ∀ u ∈ L, W.interiorPart (s := f ⁻¹' {c})
      ((isClopen_discrete _).preimage f.continuous) u ∈ L)
    (h' : ∀ c, ∀ u ∈ L', W.interiorPart (s := f ⁻¹' {c})
      ((isClopen_discrete _).preimage f.continuous) u ∈ L')
    (h'' : ∀ c, ∀ u ∈ L'', W.interiorPart (s := f ⁻¹' {c})
      ((isClopen_discrete _).preimage f.continuous) u ∈ L'') (T : Finset π) :
    ∑ c ∈ T, maslovIndex (V := W.interiorCohomology) W.interiorCupForm
        (L ⊓ W.supportedClasses (f ⁻¹' {c})) (L' ⊓ W.supportedClasses (f ⁻¹' {c}))
        (L'' ⊓ W.supportedClasses (f ⁻¹' {c})) =
      maslovIndex (V := W.interiorCohomology) W.interiorCupForm
        (L ⊓ W.supportedClasses (f ⁻¹' T)) (L' ⊓ W.supportedClasses (f ⁻¹' T))
        (L'' ⊓ W.supportedClasses (f ⁻¹' T)) := by
  classical
  induction T using Finset.induction with
  | empty =>
    have hb : W.supportedClasses (f ⁻¹' ((∅ : Finset π) : Set π)) = ⊥ := by
      rw [Finset.coe_empty, preimage_empty, Bordism.supportedClasses_eq_range isClopen_empty,
        LinearMap.range_eq_bot]
      refine LinearMap.ext fun u ↦ ?_
      have h := (Bordism.isPart_interiorPart (W := W) (isClopen_empty (X := W.carrier))).idem u
      have e := LinearMap.congr_fun (Bordism.partRest_interiorPart
        (W := W) (isClopen_empty (X := W.carrier))) (W.interiorPart isClopen_empty u)
      rw [partRest_apply, h, sub_self, Bordism.interiorPart_interiorPart,
        Bordism.interiorPart_congr _ isClopen_empty (by simp)] at e
      exact e.symm
    simp only [Finset.sum_empty, hb, inf_bot_eq]
    exact (maslovIndex_self W.interiorCupForm_isAlt _ _).symm
  | insert c T hc ih =>
    rw [Finset.sum_insert hc, ih, Finset.coe_insert, insert_eq, preimage_union]
    exact (Bordism.maslovIndex_supportedClasses_union ((isClopen_discrete _).preimage f.continuous)
      ((isClopen_discrete _).preimage f.continuous)
      ((disjoint_singleton_left.2 hc).preimage f) (h c) (h' c) (h'' c)).symm

/-- Sums over components of pieces of pieces are sums over the components. -/
theorem finsum_fibre_fibre {α β γ : Type*} [Finite α] [Finite β] (f : α → β) (g : β → γ)
    (x : α → ℤ) (c : γ) :
    ∑ᶠ b ∈ {b | g b = c}, ∑ᶠ a ∈ {a | f a = b}, x a = ∑ᶠ a ∈ {a | g (f a) = c}, x a := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [finsum_mem_eq_toFinset_sum, Set.toFinset_ofPred]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun a ↦ g (f a) = c)
    (t := Finset.univ.filter fun b ↦ g b = c) (g := f) fun a ha ↦ by simpa using ha]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨fun h ↦ ⟨h ▸ hb, h⟩, And.right⟩

/-- An image under a relation contains the parts over unions of components of the bordism. -/
theorem interiorPart_mem_relationImage (M : CornerBordism A.bordism B.bordism)
    {s : Set M.carrier} (hs : IsClopen s) {t : Set B.bordism.carrier} (ht : IsClopen t)
    (e : M.topInclusion ⁻¹' s = t) {u : B.bordism.interiorCohomology}
    (hu : u ∈ relationImage (V := A.bordism.interiorCohomology)
      (W := B.bordism.interiorCohomology) M.interiorRelation A.lagrangian) :
    B.bordism.interiorPart ht u ∈ relationImage (V := A.bordism.interiorCohomology)
      (W := B.bordism.interiorCohomology) M.interiorRelation A.lagrangian := by
  subst e
  obtain ⟨v, hv, h⟩ := mem_relationImage.1 hu
  exact mem_relationImage.2 ⟨A.bordism.interiorPart (hs.preimage M.botInclusion.continuous) v,
    A.interiorPart_mem _ v hv, M.interiorPart_mem_interiorRelation hs (p := (v, u)) h⟩

/-- A preimage under a relation contains the parts over unions of components of the bordism. -/
theorem interiorPart_mem_relationPreimage (N : CornerBordism B.bordism C.bordism)
    {s : Set N.carrier} (hs : IsClopen s) {t : Set B.bordism.carrier} (ht : IsClopen t)
    (e : N.botInclusion ⁻¹' s = t) {u : B.bordism.interiorCohomology}
    (hu : u ∈ relationPreimage (V := B.bordism.interiorCohomology)
      (W := C.bordism.interiorCohomology) N.interiorRelation C.lagrangian) :
    B.bordism.interiorPart ht u ∈ relationPreimage (V := B.bordism.interiorCohomology)
      (W := C.bordism.interiorCohomology) N.interiorRelation C.lagrangian := by
  subst e
  obtain ⟨v, hv, h⟩ := mem_relationPreimage.1 hu
  exact mem_relationPreimage.2 ⟨C.bordism.interiorPart (hs.preimage N.topInclusion.continuous) v,
    C.interiorPart_mem _ v hv, N.interiorPart_mem_interiorRelation hs (p := (u, v)) h⟩

/-- The corrections at the components of a composite in one fibre of a map of components add up
to the index on the part of the middle surface in that fibre. -/
theorem sum_gluingDefect (M : CornerBordism A.bordism B.bordism)
    (N : CornerBordism B.bordism C.bordism) {γ : Type*}
    (g : ConnectedComponents (M.vcomp N).carrier → γ) (c : γ) :
    ∑ᶠ d ∈ {d | g d = c}, gluingDefect M N d =
      maslovIndex (V := B.bordism.interiorCohomology) B.bordism.interiorCupForm
        (relationImage (V := A.bordism.interiorCohomology) (W := B.bordism.interiorCohomology)
          M.interiorRelation A.lagrangian ⊓ B.bordism.supportedClasses
            {w | g (ConnectedComponents.mk ((M.vgluing N).inl (M.topInclusion w))) = c})
        (B.lagrangian ⊓ B.bordism.supportedClasses
            {w | g (ConnectedComponents.mk ((M.vgluing N).inl (M.topInclusion w))) = c})
        (relationPreimage (V := B.bordism.interiorCohomology) (W := C.bordism.interiorCohomology)
          N.interiorRelation C.lagrangian ⊓ B.bordism.supportedClasses
            {w | g (ConnectedComponents.mk ((M.vgluing N).inl (M.topInclusion w))) = c}) := by
  let G := M.vgluing N
  refine (finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)).trans ?_
  refine (sum_maslovIndex_supportedClasses (W := B.bordism)
    (π := ConnectedComponents (M.vcomp N).carrier)
    ⟨fun w ↦ ConnectedComponents.mk (G.inl (M.topInclusion w)),
      ConnectedComponents.continuous_coe.comp (G.continuous_inl.comp M.topInclusion.continuous)⟩
    (fun d u hu ↦ ?_) (fun d ↦ B.interiorPart_mem _) (fun d u hu ↦ ?_) _).trans ?_
  · exact interiorPart_mem_relationImage M
      ((isClopen_discrete ({d} : Set (ConnectedComponents (M.vcomp N).carrier))).preimage
        (ConnectedComponents.continuous_coe.comp G.continuous_inl)) _ rfl hu
  · exact interiorPart_mem_relationPreimage N
      ((isClopen_discrete ({d} : Set (ConnectedComponents (M.vcomp N).carrier))).preimage
        (ConnectedComponents.continuous_coe.comp G.continuous_inr)) _
      (Set.ext fun w ↦ Iff.of_eq (congrArg
        (fun q ↦ ConnectedComponents.mk q = d) (G.inl_collar_zero w).symm)) hu
  · rw [Set.Finite.coe_toFinset]
    rfl

/-- Vertical composition is associative. -/
theorem vcomp_assoc (M : SignatureCornerBordism A B)
    (N : SignatureCornerBordism B C) (P : SignatureCornerBordism C D) :
    IsEquivalent ((M.vcomp N).vcomp P) (M.vcomp (N.vcomp P)) := by
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_vcomp_assoc _ _ _) fun c ↦ ?_
  let G₁ := M.bordism.vgluing N.bordism
  let G₂ := N.bordism.vgluing P.bordism
  let G := (M.bordism.vcomp N.bordism).vgluing P.bordism
  let G' := M.bordism.vgluing (N.bordism.vcomp P.bordism)
  let F := (CornerBordism.vcompAssocDiffeomorph M.bordism N.bordism P.bordism).toHomeomorph
  have hF : ∀ d, F d = (CornerBordism.vgluingAssocData M.bordism N.bordism P.bordism).toRight d :=
    fun _ ↦ rfl
  change ConnectedComponents ((M.bordism.vcomp N.bordism).vcomp P.bordism).carrier at c
  let eF : ConnectedComponents ((M.bordism.vcomp N.bordism).vcomp P.bordism).carrier →
      ConnectedComponents (M.bordism.vcomp (N.bordism.vcomp P.bordism)).carrier :=
    F.continuous.connectedComponentsMap
  have hinj : ∀ {a b}, eF a = eF b → a = b := fun {a b} h ↦ by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have := congrArg F.symm.continuous.connectedComponentsMap h
    simpa [eF] using this
  let i₁ : ConnectedComponents M.bordism.carrier →
      ConnectedComponents (M.bordism.vcomp N.bordism).carrier :=
    G₁.continuous_inl.connectedComponentsMap
  let i₂ : ConnectedComponents N.bordism.carrier →
      ConnectedComponents (M.bordism.vcomp N.bordism).carrier :=
    G₁.continuous_inr.connectedComponentsMap
  let j₁ : ConnectedComponents N.bordism.carrier →
      ConnectedComponents (N.bordism.vcomp P.bordism).carrier :=
    G₂.continuous_inl.connectedComponentsMap
  let j₂ : ConnectedComponents P.bordism.carrier →
      ConnectedComponents (N.bordism.vcomp P.bordism).carrier :=
    G₂.continuous_inr.connectedComponentsMap
  let k : ConnectedComponents (M.bordism.vcomp N.bordism).carrier →
      ConnectedComponents ((M.bordism.vcomp N.bordism).vcomp P.bordism).carrier :=
    G.continuous_inl.connectedComponentsMap
  let l : ConnectedComponents P.bordism.carrier →
      ConnectedComponents ((M.bordism.vcomp N.bordism).vcomp P.bordism).carrier :=
    G.continuous_inr.connectedComponentsMap
  let k' : ConnectedComponents (N.bordism.vcomp P.bordism).carrier →
      ConnectedComponents (M.bordism.vcomp (N.bordism.vcomp P.bordism)).carrier :=
    G'.continuous_inr.connectedComponentsMap
  let l' : ConnectedComponents M.bordism.carrier →
      ConnectedComponents (M.bordism.vcomp (N.bordism.vcomp P.bordism)).carrier :=
    G'.continuous_inl.connectedComponentsMap
  have em : ∀ a, l' a = eF (k (i₁ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact (congrArg ConnectedComponents.mk (hF (G.inl (G₁.inl q)))).symm
  have en : ∀ a, k' (j₁ a) = eF (k (i₂ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact (congrArg ConnectedComponents.mk (hF (G.inl (G₁.inr q)))).symm
  have ep : ∀ b, k' (j₂ b) = eF (l b) := fun b ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (congrArg ConnectedComponents.mk (hF (G.inr q))).symm
  let sM : Set M.bordism.carrier := {m | k (i₁ m) = c}
  let sN : Set N.bordism.carrier := {n | k (i₂ n) = c}
  let sP : Set P.bordism.carrier := {p | l p = c}
  let sB : Set B.bordism.carrier := N.bordism.botInclusion ⁻¹' sN
  let sC : Set C.bordism.carrier := N.bordism.topInclusion ⁻¹' sN
  have clN : IsClopen sN := (isClopen_discrete {a | k a = c}).preimage
    (ConnectedComponents.continuous_coe.comp G₁.continuous_inr)
  have clM : IsClopen sM := (isClopen_discrete {a | k a = c}).preimage
    (ConnectedComponents.continuous_coe.comp G₁.continuous_inl)
  have clP : IsClopen sP := (isClopen_discrete {a | l a = c}).preimage
    ConnectedComponents.continuous_coe
  have hsB : ∀ w, M.bordism.topInclusion w ∈ sM ↔ w ∈ sB := fun w ↦
    Iff.of_eq (congrArg (fun q ↦ k (ConnectedComponents.mk q) = c) (G₁.inl_collar_zero w))
  have hsC : ∀ w, P.bordism.botInclusion w ∈ sP ↔ w ∈ sC := fun w ↦
    Iff.of_eq (congrArg (fun q ↦ ConnectedComponents.mk q = c) (G.inl_collar_zero w).symm)
  have eB₁ : {w | k (ConnectedComponents.mk (G₁.inl (M.bordism.topInclusion w))) = c} = sB :=
    Set.ext hsB
  have eB₂ : {w | l' (ConnectedComponents.mk (M.bordism.topInclusion w)) = eF c} = sB :=
    Set.ext fun w ↦ ⟨fun h ↦ (hsB w).1 (hinj ((em _).symm.trans h)),
      fun h ↦ (em _).trans (congrArg eF ((hsB w).2 h))⟩
  have eC₁ : {w | k' (ConnectedComponents.mk (G₂.inl (N.bordism.topInclusion w))) = eF c} = sC :=
    Set.ext fun w ↦ ⟨fun h ↦ hinj ((en _).symm.trans h), fun h ↦ (en _).trans (congrArg eF h)⟩
  have gd₁ := sum_gluingDefect M.bordism N.bordism k c
  have gd₂ := sum_gluingDefect N.bordism P.bordism k' (eF c)
  rw [eB₁] at gd₁
  rw [eC₁] at gd₂
  have gd₃ : gluingDefect (M.bordism.vcomp N.bordism) P.bordism c =
      maslovIndex (V := C.bordism.interiorCohomology) C.bordism.interiorCupForm
        (relationImage (V := B.bordism.interiorCohomology) (W := C.bordism.interiorCohomology)
          N.bordism.interiorRelation (relationImage (V := A.bordism.interiorCohomology)
            (W := B.bordism.interiorCohomology) M.bordism.interiorRelation A.lagrangian) ⊓
          C.bordism.supportedClasses sC) (C.lagrangian ⊓ C.bordism.supportedClasses sC)
        (relationPreimage (V := C.bordism.interiorCohomology) (W := D.bordism.interiorCohomology)
          P.bordism.interiorRelation D.lagrangian ⊓ C.bordism.supportedClasses sC) := by
    unfold gluingDefect
    rw [CornerBordism.interiorRelation_vcomp, relationImage_comp]
    rfl
  have gd₄ : gluingDefect M.bordism (N.bordism.vcomp P.bordism) (eF c) =
      maslovIndex (V := B.bordism.interiorCohomology) B.bordism.interiorCupForm
        (relationImage (V := A.bordism.interiorCohomology) (W := B.bordism.interiorCohomology)
          M.bordism.interiorRelation A.lagrangian ⊓ B.bordism.supportedClasses sB)
        (B.lagrangian ⊓ B.bordism.supportedClasses sB)
        (relationPreimage (V := B.bordism.interiorCohomology) (W := C.bordism.interiorCohomology)
          N.bordism.interiorRelation (relationPreimage (V := C.bordism.interiorCohomology)
            (W := D.bordism.interiorCohomology) P.bordism.interiorRelation D.lagrangian) ⊓
          B.bordism.supportedClasses sB) := by
    unfold gluingDefect
    rw [CornerBordism.interiorRelation_vcomp, relationPreimage_comp, ← eB₂]
    rfl
  have key := (Bordism.isPart_interiorPart (W := B.bordism)
      (clN.preimage N.bordism.botInclusion.continuous)).maslovIndex_relation_assoc
    (Bordism.isPart_interiorPart (W := C.bordism) (clN.preimage N.bordism.topInclusion.continuous))
    (fun p hp ↦ N.bordism.interiorPart_mem_interiorRelation clN hp)
    B.bordism.interiorCupForm_isAlt C.bordism.interiorCupForm_isAlt
        B.bordism.interiorCupForm_nondegenerate
    C.bordism.interiorCupForm_nondegenerate N.bordism.isLagrangian_interiorRelation
    (IsLagrangian.relationImage A.bordism.interiorCupForm_isAlt B.bordism.interiorCupForm_isAlt
      A.bordism.interiorCupForm_nondegenerate B.bordism.interiorCupForm_nondegenerate
      M.bordism.isLagrangian_interiorRelation A.isLagrangian) B.isLagrangian C.isLagrangian
    (IsLagrangian.relationPreimage C.bordism.interiorCupForm_isAlt D.bordism.interiorCupForm_isAlt
      C.bordism.interiorCupForm_nondegenerate D.bordism.interiorCupForm_nondegenerate
      P.bordism.isLagrangian_interiorRelation D.isLagrangian)
    (fun _ hu ↦ interiorPart_mem_relationImage M.bordism clM _ (Set.ext hsB) hu)
    (B.interiorPart_mem _) (C.interiorPart_mem _)
    (fun _ hu ↦ interiorPart_mem_relationPreimage P.bordism clP _ (Set.ext hsC) hu)
  rw [← Bordism.supportedClasses_eq_range, ← Bordism.supportedClasses_eq_range] at key
  have s₁ : {m | l' m = eF c} = {m | k (i₁ m) = c} :=
    Set.ext fun m ↦ ⟨fun h ↦ hinj ((em m).symm.trans h), fun h ↦ (em m).trans (congrArg eF h)⟩
  have s₂ : {n | k' (j₁ n) = eF c} = {n | k (i₂ n) = c} :=
    Set.ext fun n ↦ ⟨fun h ↦ hinj ((en n).symm.trans h), fun h ↦ (en n).trans (congrArg eF h)⟩
  have s₃ : {p | k' (j₂ p) = eF c} = {p | l p = c} :=
    Set.ext fun p ↦ ⟨fun h ↦ hinj ((ep p).symm.trans h), fun h ↦ (ep p).trans (congrArg eF h)⟩
  have hL : ∑ᶠ d ∈ {d | k' d = eF c}, (((∑ᶠ n ∈ {n | j₁ n = d}, N.signature n) +
        ∑ᶠ p ∈ {p | j₂ p = d}, P.signature p) - gluingDefect N.bordism P.bordism d) = _ :=
    (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (congrArg₂ (· - ·)
      ((finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
        ((finsum_fibre_fibre j₁ k' N.signature _).trans
          (congrArg (fun t ↦ ∑ᶠ i ∈ t, N.signature i) s₂))
        ((finsum_fibre_fibre j₂ k' P.signature _).trans
          (congrArg (fun t ↦ ∑ᶠ i ∈ t, P.signature i) s₃)))) gd₂)
  have hR : ∑ᶠ d ∈ {d | k d = c}, (((∑ᶠ m ∈ {m | i₁ m = d}, M.signature m) +
        ∑ᶠ n ∈ {n | i₂ n = d}, N.signature n) - gluingDefect M.bordism N.bordism d) = _ :=
    (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (congrArg₂ (· - ·)
      ((finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
        (finsum_fibre_fibre i₁ k M.signature _) (finsum_fibre_fibre i₂ k N.signature _))) gd₁)
  have hM' := congrArg (fun t ↦ ∑ᶠ i ∈ t, M.signature i) s₁
  show ((∑ᶠ m ∈ {m | l' m = eF c}, M.signature m) +
      ∑ᶠ d ∈ {d | k' d = eF c}, (((∑ᶠ n ∈ {n | j₁ n = d}, N.signature n) +
        ∑ᶠ p ∈ {p | j₂ p = d}, P.signature p) - gluingDefect N.bordism P.bordism d)) -
      gluingDefect M.bordism (N.bordism.vcomp P.bordism) (eF c) =
    ((∑ᶠ d ∈ {d | k d = c}, (((∑ᶠ m ∈ {m | i₁ m = d}, M.signature m) +
        ∑ᶠ n ∈ {n | i₂ n = d}, N.signature n) - gluingDefect M.bordism N.bordism d)) +
      ∑ᶠ p ∈ {p | l p = c}, P.signature p) -
      gluingDefect (M.bordism.vcomp N.bordism) P.bordism c
  linarith [key]

/-- An identity cylinder above does nothing. -/
theorem vcomp_idCylinder (M : SignatureCornerBordism A B) :
    IsEquivalent M (M.vcomp (idCylinder B)) := by
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_vcomp_refl M.bordism) fun c ↦ ?_
  let G := M.bordism.vgluing (CornerBordism.refl B.bordism)
  have hi : Function.Injective G.continuous_inl.connectedComponentsMap := by
    obtain ⟨φ, -, -, -, -, -, h⟩ := CornerBordism.isEquivalentVia_vcomp_refl M.bordism
    intro a b e
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have := congrArg φ.symm.continuous.connectedComponentsMap ((h a).trans (e.trans (h b).symm))
    simpa using this
  have hd : ∀ d, gluingDefect M.bordism (CornerBordism.refl B.bordism) d = 0 := fun d ↦ by
    rw [gluingDefect, CornerBordism.relationPreimage_refl]
    exact maslovIndex_self_right B.bordism.interiorCupForm_isAlt _ _
  have hs : {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inl.connectedComponentsMap c} = {c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hi h, fun h ↦ congrArg _ h⟩
  have hz : ∀ t : Set (ConnectedComponents (CornerBordism.refl B.bordism).carrier),
      ∑ᶠ b ∈ t, (0 : ℤ) = 0 := fun t ↦ finsum_mem_zero t
  show ((∑ᶠ a ∈ {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inl.connectedComponentsMap c}, M.signature a) +
    ∑ᶠ b ∈ {b | G.continuous_inr.connectedComponentsMap b =
      G.continuous_inl.connectedComponentsMap c}, (0 : ℤ)) - gluingDefect M.bordism
          (CornerBordism.refl B.bordism) _ = _
  rw [hd, hz, hs, finsum_mem_singleton, add_zero, sub_zero]

/-- An identity cylinder below does nothing. -/
theorem idCylinder_vcomp (M : SignatureCornerBordism A B) :
    IsEquivalent M ((idCylinder A).vcomp M) := by
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_refl_vcomp M.bordism) fun c ↦ ?_
  let G := (CornerBordism.refl A.bordism).vgluing M.bordism
  have hi : Function.Injective G.continuous_inr.connectedComponentsMap := by
    obtain ⟨φ, -, -, -, -, -, h⟩ := CornerBordism.isEquivalentVia_refl_vcomp M.bordism
    intro a b e
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have := congrArg φ.symm.continuous.connectedComponentsMap ((h a).trans (e.trans (h b).symm))
    simpa using this
  have hd : ∀ d, gluingDefect (CornerBordism.refl A.bordism) M.bordism d = 0 := fun d ↦ by
    rw [gluingDefect, CornerBordism.relationImage_refl]
    exact maslovIndex_self A.bordism.interiorCupForm_isAlt _ _
  have hs : {a | G.continuous_inr.connectedComponentsMap a =
      G.continuous_inr.connectedComponentsMap c} = {c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hi h, fun h ↦ congrArg _ h⟩
  have hz : ∀ t : Set (ConnectedComponents (CornerBordism.refl A.bordism).carrier),
      ∑ᶠ b ∈ t, (0 : ℤ) = 0 := fun t ↦ finsum_mem_zero t
  show ((∑ᶠ a ∈ {a | G.continuous_inl.connectedComponentsMap a =
      G.continuous_inr.connectedComponentsMap c}, (0 : ℤ)) +
    ∑ᶠ b ∈ {b | G.continuous_inr.connectedComponentsMap b =
      G.continuous_inr.connectedComponentsMap c}, M.signature b) - gluingDefect
          (CornerBordism.refl A.bordism) M.bordism _ = _
  rw [hd, hz, hs, finsum_mem_singleton, zero_add, sub_zero]

/-- On a cylinder the points over one point of the surface share a component. -/
theorem mk_refl_eq (W : Bordism X Y) (w : W.carrier) (t t' : Icc (0 : ℝ) 1) :
    ConnectedComponents.mk (α := (CornerBordism.refl W).carrier) (w, t) =
      ConnectedComponents.mk (α := (CornerBordism.refl W).carrier) (w, t') := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  exact (isPreconnected_range (f := fun s : Icc (0 : ℝ) 1 ↦
      ConnectedComponents.mk (α := (CornerBordism.refl W).carrier) (w, s))
    (ConnectedComponents.continuous_coe.comp
      (Continuous.prodMk continuous_const continuous_id))).subsingleton ⟨t, rfl⟩ ⟨t', rfl⟩

/-- Cylinders between two structures on one surface glue to one whose integers are the sums: the
index of Lagrangians of which the first and last agree is zero. -/
theorem cylinder_vcomp_cylinder_add (A : SignatureBordism X Y)
    {L : Submodule ℝ A.bordism.interiorCohomology}
    (hL : IsLagrangian (V := A.bordism.interiorCohomology) A.bordism.interiorCupForm L)
    (hs : ∀ s, IsClopen s →
      L ≤ (L ⊓ A.bordism.supportedClasses s) ⊔ (L ⊓ A.bordism.supportedClasses sᶜ))
    (n m : ConnectedComponents (CornerBordism.refl A.bordism).carrier → ℤ) :
    IsEquivalent (A := A) (B := A) ⟨CornerBordism.refl A.bordism, n + m⟩
      (SignatureCornerBordism.vcomp (A := A) (B := ⟨A.bordism, L, hL, hs⟩) (C := A)
        ⟨CornerBordism.refl A.bordism, n⟩ ⟨CornerBordism.refl A.bordism, m⟩) := by
  let P := CornerBordism.refl A.bordism
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_vcomp_refl P) fun c ↦ ?_
  let G := P.vgluing P
  let i : ConnectedComponents P.carrier → ConnectedComponents G.Space :=
    G.continuous_inl.connectedComponentsMap
  let j : ConnectedComponents P.carrier → ConnectedComponents G.Space :=
    G.continuous_inr.connectedComponentsMap
  have hij : j = i := funext fun a ↦ by
    obtain ⟨⟨w, t⟩, rfl⟩ := ConnectedComponents.surjective_coe a
    calc ConnectedComponents.mk (G.inr (w, t))
      _ = ConnectedComponents.mk (G.inr (P.botInclusion w)) :=
          congrArg j (mk_refl_eq A.bordism w t (P.botInclusion w).2)
      _ = ConnectedComponents.mk (G.inl (P.topInclusion w)) :=
          congrArg ConnectedComponents.mk (G.inl_collar_zero w).symm
      _ = i (ConnectedComponents.mk (w, t)) :=
          congrArg i (mk_refl_eq A.bordism w (P.topInclusion w).2 t)
  have hi : Function.Injective i := by
    obtain ⟨φ, -, -, -, -, -, h⟩ := CornerBordism.isEquivalentVia_vcomp_refl P
    intro a b e
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have := congrArg φ.symm.continuous.connectedComponentsMap ((h a).trans (e.trans (h b).symm))
    simpa using this
  have hd : ∀ d, gluingDefect (A := A) (B := ⟨A.bordism, L, hL, hs⟩) (C := A) P P d = 0 :=
    fun d ↦ by
      rw [gluingDefect, CornerBordism.relationImage_refl, CornerBordism.relationPreimage_refl]
      exact maslovIndex_self_outer A.bordism.interiorCupForm_isAlt _ _
  have ht : {a | i a = i c} = {c} :=
    Set.ext fun a ↦ ⟨fun h ↦ hi h, fun h ↦ congrArg _ h⟩
  show ((∑ᶠ a ∈ {a | i a = i c}, n a) + ∑ᶠ b ∈ {b | j b = i c}, m b) -
    gluingDefect (A := A) (B := ⟨A.bordism, L, hL, hs⟩) (C := A) P P (i c) = n c + m c
  rw [hd, hij, ht, finsum_mem_singleton, finsum_mem_singleton, sub_zero]

end SignatureCornerBordism

end Canon

end
