import Canon.Other.Proofs.Lemmas.Manifold.Glue.Assoc
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Sum
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.TQFT.UnorientedBordism

/-!
# Laws of composition and disjoint union of unoriented bordisms

Up to equivalence, composition is associative, cylinders of diffeomorphisms reparametrise the
boundary (so identity cylinders are units), and disjoint union is associative, symmetric, unital
and compatible with composition.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon.UnorientedBordism

variable {d : ℕ} {X Y Z X' Y' : ClosedManifold d}

theorem comp_congr {W₁ W₂ : UnorientedBordism X Y} {V₁ V₂ : UnorientedBordism Y Z}
    (hW : IsEquivalent W₁ W₂)
    (hV : IsEquivalent V₁ V₂) : IsEquivalent (W₁.comp V₁) (W₂.comp V₂) := by
  obtain ⟨φ, hin, hout⟩ := hW
  obtain ⟨ψ, hin', hout'⟩ := hV
  refine ⟨Canon.Manifold.CollarGluing.congr (G := W₁.gluing V₁) (G' := W₂.gluing V₂) hout hin',
    fun x ↦ ?_, fun z ↦ ?_⟩
  · exact (hin x).mono fun p hp ↦ congrArg (W₂.gluing V₂).inl hp
  · exact (hout' z).mono fun p hp ↦ congrArg (W₂.gluing V₂).inr hp

theorem comp_assoc {U : ClosedManifold d} (W₁ : UnorientedBordism X Y) (W₂ : UnorientedBordism Y Z)
    (W₃ : UnorientedBordism Z U) : IsEquivalent ((W₁.comp W₂).comp W₃) (W₁.comp (W₂.comp W₃)) := by
  have h : Canon.Manifold.CollarGluing.AssocData (W₁.gluing W₂) (W₂.gluing W₃)
      ((W₁.comp W₂).gluing W₃) (W₁.gluing (W₂.comp W₃)) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, W₂.disjoint_collars⟩
  exact ⟨h.diffeomorph,
    fun x ↦ Eventually.of_forall fun p ↦ rfl,
    fun y ↦ Eventually.of_forall fun p ↦ rfl⟩

open Canon.Manifold in
theorem cylinder_comp (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier) (W : UnorientedBordism Y Z) :
    IsEquivalent (W.precomp φ) ((cylinder φ).comp W) := by
  let G₀ : CollarGluing (𝓡 d) X.carrier (X.carrier × Icc (0 : ℝ) 1) W.carrier :=
    { collar₁ := cylinderCollarTop X.carrier
      collar₂ := (W.precomp φ).inCollar
      injective₁ := cylinderCollarTop_injective
      injective₂ := (W.precomp φ).isOpenEmbedding_inCollar.injective
      isLocalDiffeomorph₁ := isLocalDiffeomorph_cylinderCollarTop
      isLocalDiffeomorph₂ := (W.precomp φ).isLocalDiffeomorph_inCollar
      isClosed₁ := (isCompact_range (isOpenEmbedding_cylinderCollarTop.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed
      isClosed₂ := (isCompact_range ((W.precomp φ).isOpenEmbedding_inCollar.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed }
  let G₁ : CollarGluing (𝓡 d) Y.carrier (X.carrier × Icc (0 : ℝ) 1) W.carrier :=
    (cylinder φ).gluing W
  have hR : CollarGluing.IsReparam G₀ G₁ φ := by
    refine ⟨fun p ↦ ?_, fun p ↦ rfl⟩
    change cylinderCollarTop X.carrier p = cylinderCollarTop X.carrier (φ.symm (φ p.1), p.2)
    rw [φ.symm_apply_apply]
  have hC := G₀.isCylinderGluing_inr rfl
  refine ⟨hC.absorbDiffeomorph.trans hR.diffeomorph, fun x ↦ ?_, fun z ↦ ?_⟩
  · filter_upwards [Bordism.eventually_halfLineCoord_lt x
        (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
    exact congrArg hR.toFun (G₀.absorbMap_collar₂ rfl (y := p.1) (s := p.2) hp.le)
  · obtain ⟨ε, hε, h⟩ := hC.exists_absorbMap_eq_left W.isOpenEmbedding_outCollar.continuous
      fun z' hz' ↦ disjoint_left.1 (W.precomp φ).disjoint_collars hz' ⟨(z', 0), rfl⟩
    filter_upwards [Bordism.eventually_halfLineCoord_lt z hε] with p hp
    exact congrArg hR.toFun (h p.1 p.2 hp)

open Canon.Manifold in
theorem comp_cylinder {Y₁ : ClosedManifold d} (W : UnorientedBordism X Y)
    (φ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier) :
    IsEquivalent (W.postcomp φ) (W.comp (cylinder φ)) := by
  let G : CollarGluing (𝓡 d) Y.carrier W.carrier (Y.carrier × Icc (0 : ℝ) 1) :=
    W.gluing (cylinder φ)
  have hC := G.isCylinderGluing_inl rfl
  refine ⟨hC.absorbDiffeomorph,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨ε, hε, h⟩ := hC.exists_absorbMap_eq_left W.isOpenEmbedding_inCollar.continuous
      fun x' hx' ↦ disjoint_left.1 W.disjoint_collars ⟨(x', 0), rfl⟩ hx'
    filter_upwards [Bordism.eventually_halfLineCoord_lt x hε] with p hp
    exact h p.1 p.2 hp
  · filter_upwards [Bordism.eventually_halfLineCoord_lt y
        (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
    exact G.absorbMap_collar₁ rfl (y := φ.symm p.1) (s := p.2) hp.le

/-- A reparametrised identity cylinder is a mapping cylinder. -/
theorem precomp_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier) :
    IsEquivalent (cylinder (φ.trans ψ)) ((cylinder ψ).precomp φ) :=
  ⟨φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞),
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ Eventually.of_forall fun p ↦ Prod.ext (φ.apply_symm_apply (ψ.symm p.1)) rfl⟩

open Canon.Manifold in
theorem cylinder_sum (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (ψ : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier) :
    IsEquivalent (cylinder (φ.sumCongr ψ)) ((cylinder φ).sum (cylinder ψ)) := by
  have hl : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞
      (sumProdMap (id : X.carrier × Icc (0 : ℝ) 1 → _) (id : X'.carrier × Icc (0 : ℝ) 1 → _)) :=
    isLocalDiffeomorph_sumProdMap (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
  refine ⟨hl.diffeomorphOfBijective ⟨?_, ?_⟩,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩ ⟨b | b, u⟩ hab <;> simp [sumProdMap] at hab <;> simp [hab]
  · rintro (⟨a, t⟩ | ⟨a, t⟩)
    exacts [⟨(Sum.inl a, t), rfl⟩, ⟨(Sum.inr a, t), rfl⟩]
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl

theorem sum_assoc {X'' Y'' : ClosedManifold d} (f : UnorientedBordism X Y)
    (g : UnorientedBordism X' Y')
    (h : UnorientedBordism X'' Y'') :
    IsEquivalent (((f.sum g).sum h).postcomp
      (Diffeomorph.sumAssoc (𝓡 d) Y.carrier ∞ Y'.carrier Y''.carrier)) ((f.sum (g.sum h)).precomp
      (Diffeomorph.sumAssoc (𝓡 d) X.carrier ∞ X'.carrier X''.carrier)) := by
  refine ⟨Diffeomorph.sumAssoc (collarModel d) f.carrier ∞ g.carrier h.carrier,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨(a | a) | a, t⟩ <;> rfl
  · rintro ⟨a | a | a, t⟩ <;> rfl

theorem sum_swap (f : UnorientedBordism X Y) (g : UnorientedBordism X' Y') :
    IsEquivalent ((f.sum g).postcomp
      (Diffeomorph.sumComm (𝓡 d) Y.carrier ∞ Y'.carrier)) ((g.sum f).precomp
      (Diffeomorph.sumComm (𝓡 d) X.carrier ∞ X'.carrier)) := by
  refine ⟨Diffeomorph.sumComm (collarModel d) f.carrier ∞ g.carrier,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl

theorem sum_left_empty {U V : ClosedManifold d} [IsEmpty U.carrier] [IsEmpty V.carrier]
    (e : UnorientedBordism U V) [IsEmpty e.carrier] (f : UnorientedBordism X Y) :
    IsEquivalent ((e.sum f).postcomp
      ((Diffeomorph.sumComm (𝓡 d) V.carrier ∞ Y.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞))) (f.precomp ((Diffeomorph.sumComm
            (𝓡 d) U.carrier ∞ X.carrier).trans
        (Diffeomorph.sumEmpty (𝓡 d) X.carrier ∞))) := by
  refine ⟨(Diffeomorph.sumComm (collarModel d) e.carrier ∞ f.carrier).trans
      (Diffeomorph.sumEmpty (collarModel d) f.carrier ∞),
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩
    · exact isEmptyElim a
    · rfl
  · exact fun _ ↦ rfl

theorem sum_right_empty {U V : ClosedManifold d} [IsEmpty U.carrier] [IsEmpty V.carrier]
    (e : UnorientedBordism U V) [IsEmpty e.carrier] (f : UnorientedBordism X Y) :
    IsEquivalent ((f.sum e).postcomp
      (Diffeomorph.sumEmpty (𝓡 d) Y.carrier ∞)) (f.precomp (Diffeomorph.sumEmpty
          (𝓡 d) X.carrier ∞)) := by
  refine ⟨Diffeomorph.sumEmpty (collarModel d) f.carrier ∞,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩
    · rfl
    · exact isEmptyElim a
  · exact fun _ ↦ rfl

theorem sum_congr {W₁ W₂ : UnorientedBordism X Y} {V₁ V₂ : UnorientedBordism X' Y'}
    (hW : IsEquivalent W₁ W₂)
    (hV : IsEquivalent V₁ V₂) : IsEquivalent (W₁.sum V₁) (W₂.sum V₂) := by
  obtain ⟨φ, hin, hout⟩ := hW
  obtain ⟨ψ, hin', hout'⟩ := hV
  refine ⟨φ.sumCongr ψ, ?_, ?_⟩
  · rintro (x | x)
    · exact Eventually.filter_mono
        ((IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le (x, 0))
        (eventually_map.2 ((hin x).mono fun p hp ↦ congrArg Sum.inl hp))
    · exact Eventually.filter_mono
        ((IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le (x, 0))
        (eventually_map.2 ((hin' x).mono fun p hp ↦ congrArg Sum.inr hp))
  · rintro (x | x)
    · exact Eventually.filter_mono
        ((IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le (x, 0))
        (eventually_map.2 ((hout x).mono fun p hp ↦ congrArg Sum.inl hp))
    · exact Eventually.filter_mono
        ((IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le (x, 0))
        (eventually_map.2 ((hout' x).mono fun p hp ↦ congrArg Sum.inr hp))

theorem sum_comp_sum {Z' : ClosedManifold d} (W : UnorientedBordism X Y) (V : UnorientedBordism Y Z)
    (W' : UnorientedBordism X' Y') (V' : UnorientedBordism Y' Z') :
    IsEquivalent ((W.comp V).sum (W'.comp V')) ((W.sum W').comp (V.sum V')) := by
  have h : Canon.Manifold.CollarGluing.SumData (W.gluing V) (W'.gluing V')
      ((W.sum W').gluing (V.sum V')) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨h.diffeomorph,
    fun x ↦ Eventually.of_forall ?_, fun x ↦ Eventually.of_forall ?_⟩
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl

end Canon.UnorientedBordism
