import Canon.Other.Proofs.Lemmas.Manifold.Glue.Assoc
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Laws of composition and disjoint union of bordisms

Up to equivalence, composition is associative, cylinders of diffeomorphisms reparametrise the
boundary (so identity cylinders are units), and disjoint union is associative, symmetric, unital
and compatible with composition.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {X Y Z X' Y' : ClosedOrientedManifold d}

theorem eventually_halfLineCoord_lt {M : Type*} [TopologicalSpace M] (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : M × EuclideanHalfSpace 1 in 𝓝 (x, 0), Canon.Manifold.halfLineCoord p.2 < ε :=
  ((Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).tendsto' _ _ rfl).eventually
    (gt_mem_nhds hε)

theorem comp_congr {W₁ W₂ : Bordism X Y} {V₁ V₂ : Bordism Y Z} (hW : IsEquivalent W₁ W₂)
    (hV : IsEquivalent V₁ V₂) : IsEquivalent (W₁.comp V₁) (W₂.comp V₂) := by
  obtain ⟨φ, hφ, hin, hout⟩ := hW
  obtain ⟨ψ, hψ, hin', hout'⟩ := hV
  refine ⟨Canon.Manifold.CollarGluing.congr (G := W₁.gluing V₁) (G' := W₂.gluing V₂) hout hin',
    Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := W₁.isOrientationPreserving_gluing₁ V₁) (hc₂ := W₁.isOrientationReversing_gluing₂ V₁)
      (hc₁' := W₂.isOrientationPreserving_gluing₁ V₂) (hc₂' := W₂.isOrientationReversing_gluing₂ V₂)
      hout hin' hφ hψ,
    fun x ↦ ?_, fun z ↦ ?_⟩
  · exact (hin x).mono fun p hp ↦ congrArg (W₂.gluing V₂).inl hp
  · exact (hout' z).mono fun p hp ↦ congrArg (W₂.gluing V₂).inr hp

theorem comp_assoc {U : ClosedOrientedManifold d} (W₁ : Bordism X Y) (W₂ : Bordism Y Z)
    (W₃ : Bordism Z U) : IsEquivalent ((W₁.comp W₂).comp W₃) (W₁.comp (W₂.comp W₃)) := by
  have h : Canon.Manifold.CollarGluing.AssocData (W₁.gluing W₂) (W₂.gluing W₃)
      ((W₁.comp W₂).gluing W₃) (W₁.gluing (W₂.comp W₃)) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, W₂.disjoint_collars⟩
  exact ⟨h.diffeomorph, h.isOrientationPreserving_diffeomorph
      (a₁ := W₁.isOrientationPreserving_gluing₁ W₂) (a₂ := W₁.isOrientationReversing_gluing₂ W₂)
      (b₁ := W₂.isOrientationPreserving_gluing₁ W₃) (b₂ := W₂.isOrientationReversing_gluing₂ W₃)
      (d₁ := (W₁.comp W₂).isOrientationPreserving_gluing₁ W₃)
      (d₂ := (W₁.comp W₂).isOrientationReversing_gluing₂ W₃)
      (e₁ := W₁.isOrientationPreserving_gluing₁ (W₂.comp W₃))
      (e₂ := W₁.isOrientationReversing_gluing₂ (W₂.comp W₃)),
    fun x ↦ Eventually.of_forall fun p ↦ rfl,
    fun y ↦ Eventually.of_forall fun p ↦ rfl⟩

open Canon.Manifold in
theorem cylinder_comp (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ) (W : Bordism Y Z) :
    IsEquivalent (W.precomp φ hφ) ((cylinder φ hφ).comp W) := by
  let G₀ : CollarGluing (𝓡 d) X.carrier (X.carrier × Icc (0 : ℝ) 1) W.carrier :=
    { collar₁ := cylinderCollarTop X.carrier
      collar₂ := (W.precomp φ hφ).inCollar
      injective₁ := cylinderCollarTop_injective
      injective₂ := (W.precomp φ hφ).isOpenEmbedding_inCollar.injective
      isLocalDiffeomorph₁ := isLocalDiffeomorph_cylinderCollarTop
      isLocalDiffeomorph₂ := (W.precomp φ hφ).isLocalDiffeomorph_inCollar
      isClosed₁ := (isCompact_range (isOpenEmbedding_cylinderCollarTop.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed
      isClosed₂ := (isCompact_range ((W.precomp φ hφ).isOpenEmbedding_inCollar.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed }
  let G₁ : CollarGluing (𝓡 d) Y.carrier (X.carrier × Icc (0 : ℝ) 1) W.carrier :=
    (cylinder φ hφ).gluing W
  have hR : CollarGluing.IsReparam G₀ G₁ φ := by
    refine ⟨fun p ↦ ?_, fun p ↦ rfl⟩
    change cylinderCollarTop X.carrier p = cylinderCollarTop X.carrier (φ.symm (φ p.1), p.2)
    rw [φ.symm_apply_apply]
  have hC := G₀.isCylinderGluing_inr rfl
  have hc₁ : IsOrientationPreserving (-X.collarOrientation) X.cylinderOrientation
      G₀.collar₁ := fun p ↦
    preservesOrientationAt_neg_left_iff.2 (isOrientationReversing_cylinderCollarTop X p)
  have hc₂ : IsOrientationReversing (-X.collarOrientation) W.orientation G₀.collar₂ :=
    isOrientationPreserving_neg_neg_iff.2 (W.precomp φ hφ).isOrientationPreserving_inCollar
  refine ⟨hC.absorbDiffeomorph.trans hR.diffeomorph, ?_, fun x ↦ ?_, fun z ↦ ?_⟩
  · refine IsOrientationPreserving.comp (P := ((cylinder φ hφ).comp W).carrier)
      (g := hR.diffeomorph) (o' := G₀.orientation hc₁ hc₂) ?_ ?_
      (hR.diffeomorph.mdifferentiable (by simp))
      (hC.absorbDiffeomorph.mdifferentiable (by simp))
    · exact hR.isOrientationPreserving_diffeomorph (a₁ := hc₁) (a₂ := hc₂)
        (b₁ := (cylinder φ hφ).isOrientationPreserving_gluing₁ W)
        (b₂ := (cylinder φ hφ).isOrientationReversing_gluing₂ W)
    · exact G₀.isOrientationPreserving_absorbMap_inr rfl (hc₁ := hc₁) (hc₂ := hc₂)
  · filter_upwards [eventually_halfLineCoord_lt x (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
    exact congrArg hR.toFun (G₀.absorbMap_collar₂ rfl (y := p.1) (s := p.2) hp.le)
  · obtain ⟨ε, hε, h⟩ := hC.exists_absorbMap_eq_left W.isOpenEmbedding_outCollar.continuous
      fun z' hz' ↦ disjoint_left.1 (W.precomp φ hφ).disjoint_collars hz' ⟨(z', 0), rfl⟩
    filter_upwards [eventually_halfLineCoord_lt z hε] with p hp
    exact congrArg hR.toFun (h p.1 p.2 hp)

open Canon.Manifold in
theorem comp_cylinder {Y₁ : ClosedOrientedManifold d} (W : Bordism X Y)
    (φ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hφ : IsOrientationPreserving Y.orientation Y₁.orientation φ) :
    IsEquivalent (W.postcomp φ hφ) (W.comp (cylinder φ hφ)) := by
  let G : CollarGluing (𝓡 d) Y.carrier W.carrier (Y.carrier × Icc (0 : ℝ) 1) :=
    W.gluing (cylinder φ hφ)
  have hC := G.isCylinderGluing_inl rfl
  refine ⟨hC.absorbDiffeomorph, G.isOrientationPreserving_absorbMap_inl rfl
      (hc₁ := W.isOrientationPreserving_gluing₁ (cylinder φ hφ))
      (hc₂ := W.isOrientationReversing_gluing₂ (cylinder φ hφ)),
    fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨ε, hε, h⟩ := hC.exists_absorbMap_eq_left W.isOpenEmbedding_inCollar.continuous
      fun x' hx' ↦ disjoint_left.1 W.disjoint_collars ⟨(x', 0), rfl⟩ hx'
    filter_upwards [eventually_halfLineCoord_lt x hε] with p hp
    exact h p.1 p.2 hp
  · filter_upwards [eventually_halfLineCoord_lt y (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
    exact G.absorbMap_collar₁ rfl (y := φ.symm p.1) (s := p.2) hp.le

/-- A reparametrised identity cylinder is a mapping cylinder. -/
theorem precomp_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)
    (h : IsOrientationPreserving X.orientation Z.orientation (φ.trans ψ)) :
    IsEquivalent (cylinder (φ.trans ψ) h) ((cylinder ψ hψ).precomp φ hφ) :=
  ⟨φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞),
    hφ.prodMap (isOrientationPreserving_id _) (φ.mdifferentiable (by simp)) mdifferentiable_id,
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ Eventually.of_forall fun p ↦ Prod.ext (φ.apply_symm_apply (ψ.symm p.1)) rfl⟩

open Canon.Manifold in
theorem cylinder_sum (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (ψ : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier)
    (hψ : IsOrientationPreserving X'.orientation Y'.orientation ψ)
    (h : IsOrientationPreserving (X.disjointUnion X').orientation
      (Y.disjointUnion Y').orientation (φ.sumCongr ψ)) :
    IsEquivalent (cylinder (φ.sumCongr ψ) h) ((cylinder φ hφ).sum (cylinder ψ hψ)) := by
  have hl : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞
      (sumProdMap (id : X.carrier × Icc (0 : ℝ) 1 → _) (id : X'.carrier × Icc (0 : ℝ) 1 → _)) :=
    isLocalDiffeomorph_sumProdMap (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
  refine ⟨hl.diffeomorphOfBijective ⟨?_, ?_⟩,
    isOrientationPreserving_sumProdMap (isOrientationPreserving_id _) (isOrientationPreserving_id _)
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩ ⟨b | b, u⟩ hab <;> simp [sumProdMap] at hab <;> simp [hab]
  · rintro (⟨a, t⟩ | ⟨a, t⟩)
    exacts [⟨(Sum.inl a, t), rfl⟩, ⟨(Sum.inr a, t), rfl⟩]
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl

theorem sum_assoc {X'' Y'' : ClosedOrientedManifold d} (f : Bordism X Y) (g : Bordism X' Y')
    (h : Bordism X'' Y'')
    (hα : IsOrientationPreserving ((X.disjointUnion X').disjointUnion X'').orientation
      (X.disjointUnion (X'.disjointUnion X'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) X.carrier ∞ X'.carrier X''.carrier))
    (hα' : IsOrientationPreserving ((Y.disjointUnion Y').disjointUnion Y'').orientation
      (Y.disjointUnion (Y'.disjointUnion Y'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) Y.carrier ∞ Y'.carrier Y''.carrier)) :
    IsEquivalent (((f.sum g).sum h).postcomp _ hα') ((f.sum (g.sum h)).precomp _ hα) := by
  refine ⟨Diffeomorph.sumAssoc (collarModel d) f.carrier ∞ g.carrier h.carrier,
    isOrientationPreserving_sumAssoc _ _ _ (by simp),
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨(a | a) | a, t⟩ <;> rfl
  · rintro ⟨a | a | a, t⟩ <;> rfl

theorem sum_swap (f : Bordism X Y) (g : Bordism X' Y')
    (hβ : IsOrientationPreserving (X.disjointUnion X').orientation
      (X'.disjointUnion X).orientation (Diffeomorph.sumComm (𝓡 d) X.carrier ∞ X'.carrier))
    (hβ' : IsOrientationPreserving (Y.disjointUnion Y').orientation
      (Y'.disjointUnion Y).orientation (Diffeomorph.sumComm (𝓡 d) Y.carrier ∞ Y'.carrier)) :
    IsEquivalent ((f.sum g).postcomp _ hβ') ((g.sum f).precomp _ hβ) := by
  refine ⟨Diffeomorph.sumComm (collarModel d) f.carrier ∞ g.carrier,
    isOrientationPreserving_sumComm _ _,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl

theorem sum_left_empty {U V : ClosedOrientedManifold d} [IsEmpty U.carrier] [IsEmpty V.carrier]
    (e : Bordism U V) [IsEmpty e.carrier] (f : Bordism X Y)
    (hl : IsOrientationPreserving (U.disjointUnion X).orientation X.orientation
      ((Diffeomorph.sumComm (𝓡 d) U.carrier ∞ X.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) X.carrier ∞)))
    (hl' : IsOrientationPreserving (V.disjointUnion Y).orientation Y.orientation
      ((Diffeomorph.sumComm (𝓡 d) V.carrier ∞ Y.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞))) :
    IsEquivalent ((e.sum f).postcomp _ hl') (f.precomp _ hl) := by
  refine ⟨(Diffeomorph.sumComm (collarModel d) e.carrier ∞ f.carrier).trans
      (Diffeomorph.sumEmpty (collarModel d) f.carrier ∞),
    (isOrientationPreserving_sumEmpty f.orientation e.orientation (n := ∞) (by simp)).comp
      (isOrientationPreserving_sumComm e.orientation f.orientation (n := ∞))
      (Diffeomorph.mdifferentiable _ (by simp)) (Diffeomorph.mdifferentiable _ (by simp)),
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩
    · exact isEmptyElim a
    · rfl
  · exact fun _ ↦ rfl

theorem sum_right_empty {U V : ClosedOrientedManifold d} [IsEmpty U.carrier] [IsEmpty V.carrier]
    (e : Bordism U V) [IsEmpty e.carrier] (f : Bordism X Y)
    (hr : IsOrientationPreserving (X.disjointUnion U).orientation X.orientation
      (Diffeomorph.sumEmpty (𝓡 d) X.carrier ∞))
    (hr' : IsOrientationPreserving (Y.disjointUnion V).orientation Y.orientation
      (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞)) :
    IsEquivalent ((f.sum e).postcomp _ hr') (f.precomp _ hr) := by
  refine ⟨Diffeomorph.sumEmpty (collarModel d) f.carrier ∞,
    isOrientationPreserving_sumEmpty _ _ (by simp),
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩
    · rfl
    · exact isEmptyElim a
  · exact fun _ ↦ rfl

/-- Maps agreeing with collars near a zero section agree side by side with those of the disjoint
union. -/
theorem eventuallyEq_sumProdMap {A A' B B' : Type*} {f : A → B} {g : A' → B'}
    {c : X.Collar → A} {c' : X'.Collar → A'} {e : X.Collar → B} {e' : X'.Collar → B'}
    (h : ∀ x, f ∘ c =ᶠ[𝓝 (x, 0)] e) (h' : ∀ x, g ∘ c' =ᶠ[𝓝 (x, 0)] e')
    (x : X.carrier ⊕ X'.carrier) :
    Sum.map f g ∘ Manifold.sumProdMap c c' =ᶠ[𝓝 (x, 0)] Manifold.sumProdMap e e' := by
  rcases x with x | x
  · exact Eventually.filter_mono
      ((IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le (x, 0))
      (eventually_map.2 ((h x).mono fun p hp ↦ congrArg Sum.inl hp))
  · exact Eventually.filter_mono
      ((IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le (x, 0))
      (eventually_map.2 ((h' x).mono fun p hp ↦ congrArg Sum.inr hp))

theorem sum_congr {W₁ W₂ : Bordism X Y} {V₁ V₂ : Bordism X' Y'} (hW : IsEquivalent W₁ W₂)
    (hV : IsEquivalent V₁ V₂) : IsEquivalent (W₁.sum V₁) (W₂.sum V₂) := by
  obtain ⟨φ, hφ, hin, hout⟩ := hW
  obtain ⟨ψ, hψ, hin', hout'⟩ := hV
  exact ⟨φ.sumCongr ψ, hφ.sumMap hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)),
    eventuallyEq_sumProdMap hin hin', eventuallyEq_sumProdMap hout hout'⟩

theorem sum_comp_sum {Z' : ClosedOrientedManifold d} (W : Bordism X Y) (V : Bordism Y Z)
    (W' : Bordism X' Y') (V' : Bordism Y' Z') :
    IsEquivalent ((W.comp V).sum (W'.comp V')) ((W.sum W').comp (V.sum V')) := by
  have h : Canon.Manifold.CollarGluing.SumData (W.gluing V) (W'.gluing V')
      ((W.sum W').gluing (V.sum V')) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨h.diffeomorph, h.isOrientationPreserving_diffeomorph
      (a₁ := W.isOrientationPreserving_gluing₁ V) (a₂ := W.isOrientationReversing_gluing₂ V)
      (b₁ := W'.isOrientationPreserving_gluing₁ V') (b₂ := W'.isOrientationReversing_gluing₂ V')
      (c₁ := (W.sum W').isOrientationPreserving_gluing₁ (V.sum V'))
      (c₂ := (W.sum W').isOrientationReversing_gluing₂ (V.sum V')),
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl

end Canon.Bordism
