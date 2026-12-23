import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Sum
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumRelation
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureHorizontal
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureSum
import Canon.Other.Proofs.TQFT.LabelledTensor

/-!
# Disjoint union with signatures

Disjoint union respects equivalence, sends cylinders to cylinders and commutes with both
compositions: on summed classes the correction of a composite is the sum of those of the parts.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y Z X' Y' Z' : ClosedOrientedManifold 1}

namespace Bordism

variable {W : Bordism X Y} {V : Bordism X' Y'}

theorem summedClasses_inf (L K : Submodule ℝ W.interiorCohomology)
    (L' K' : Submodule ℝ V.interiorCohomology) :
    W.summedClasses V L L' ⊓ W.summedClasses V K K' = W.summedClasses V (L ⊓ K) (L' ⊓ K') := by
  ext u
  simp only [Submodule.mem_inf, mem_summedClasses]
  tauto

theorem sumFst_interiorMap {W' : Bordism X Y} {V' : Bordism X' Y'} (φ : Iso W W') (ψ : Iso V V')
    (v : (W'.sum V').interiorCohomology) :
    W.sumFst V ((φ.sum ψ).interiorMap v) = φ.interiorMap (W'.sumFst V' v) :=
  Subtype.ext <| by
    show RealFirstCohomology.map _ (RealFirstCohomology.map _ v.1) =
      RealFirstCohomology.map _ (RealFirstCohomology.map _ v.1)
    rw [RealFirstCohomology.map_map, RealFirstCohomology.map_map]
    rfl

theorem sumSnd_interiorMap {W' : Bordism X Y} {V' : Bordism X' Y'} (φ : Iso W W') (ψ : Iso V V')
    (v : (W'.sum V').interiorCohomology) :
    W.sumSnd V ((φ.sum ψ).interiorMap v) = ψ.interiorMap (W'.sumSnd V' v) :=
  Subtype.ext <| by
    show RealFirstCohomology.map _ (RealFirstCohomology.map _ v.1) =
      RealFirstCohomology.map _ (RealFirstCohomology.map _ v.1)
    rw [RealFirstCohomology.map_map, RealFirstCohomology.map_map]
    rfl

end Bordism

namespace SignatureCornerBordism

variable {A A' A'' : SignatureBordism X Y} {B B' B'' : SignatureBordism X' Y'}

/-- A sum over the components of a disjoint union in one fibre is the sum over those of the two
parts. -/
theorem finsum_sum_signature (M : SignatureCornerBordism A A') (N : SignatureCornerBordism B B')
    {γ : Type*} (k : ConnectedComponents (M.sum N).bordism.carrier → γ) (c : γ) :
    ∑ᶠ a ∈ {a | k a = c}, (M.sum N).signature a =
      (∑ᶠ a ∈ {a | k ((continuous_inl (Y := N.bordism.carrier)).connectedComponentsMap a) = c},
          M.signature a) +
        ∑ᶠ b ∈ {b | k ((continuous_inr (X := M.bordism.carrier)).connectedComponentsMap b) = c},
          N.signature b := by
  let e := TQFT.Labelling.sumComponentsEquiv M.bordism.carrier N.bordism.carrier
  let l : ConnectedComponents M.bordism.carrier → ConnectedComponents (M.sum N).bordism.carrier :=
    fun a ↦ e.symm (Sum.inl a)
  let r : ConnectedComponents N.bordism.carrier → ConnectedComponents (M.sum N).bordism.carrier :=
    fun b ↦ e.symm (Sum.inr b)
  have hl : Function.Injective l := e.symm.injective.comp Sum.inl_injective
  have hr : Function.Injective r := e.symm.injective.comp Sum.inr_injective
  have hu : {a | k a = c} = l '' {a | k (l a) = c} ∪ r '' {b | k (r b) = c} := by
    refine Set.ext fun a ↦ ⟨fun h ↦ ?_, ?_⟩
    · rcases ha : e a with x | x
      · have ea : l x = a := e.symm_apply_eq.2 ha.symm
        exact Or.inl ⟨x, (congrArg k ea).trans h, ea⟩
      · have ea : r x = a := e.symm_apply_eq.2 ha.symm
        exact Or.inr ⟨x, (congrArg k ea).trans h, ea⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  have hd : Disjoint (l '' {a | k (l a) = c}) (r '' {b | k (r b) = c}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    exact Sum.inr_ne_inl (e.symm.injective h)
  rw [hu, finsum_mem_union hd (Set.toFinite _) (Set.toFinite _), finsum_mem_image hl.injOn,
    finsum_mem_image hr.injOn]
  refine congrArg₂ (· + ·) (finsum_mem_congr rfl fun a _ ↦ ?_) (finsum_mem_congr rfl fun b _ ↦ ?_)
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe b
    rfl

/-- Disjoint union respects equivalence. -/
theorem sum_congr {M M' : SignatureCornerBordism A A'} {N N' : SignatureCornerBordism B B'}
    (hM : IsEquivalent M M') (hN : IsEquivalent N N') : IsEquivalent (M.sum N) (M'.sum N') := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := hM
  obtain ⟨ψ, hψ, hb', ht', hi', ho', hn'⟩ := hN
  refine ⟨φ.sumCongr ψ,
    hφ.sumMap hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)), ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | w)
    · exact Manifold.eventually_nhds_inl_prod ((hb w).mono fun _ h ↦ congrArg Sum.inl h)
    · exact Manifold.eventually_nhds_inr_prod ((hb' w).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro (w | w)
    · exact Manifold.eventually_nhds_inl_prod ((ht w).mono fun _ h ↦ congrArg Sum.inl h)
    · exact Manifold.eventually_nhds_inr_prod ((ht' w).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro ⟨x | x, u⟩
    · exact Manifold.eventually_corner_inl ((hi (x, u)).mono fun _ h ↦ congrArg Sum.inl h)
    · exact Manifold.eventually_corner_inr ((hi' (x, u)).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro ⟨y | y, u⟩
    · exact Manifold.eventually_corner_inl ((ho (y, u)).mono fun _ h ↦ congrArg Sum.inl h)
    · exact Manifold.eventually_corner_inr ((ho' (y, u)).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro (p | p)
    exacts [hn p, hn' p]

/-- Disjoint union keeps matching Lagrangians matching. -/
theorem MatchesLagrangians.sum {φ : Bordism.Iso A.bordism A'.bordism}
    {ψ : Bordism.Iso B.bordism B'.bordism} (hφ : MatchesLagrangians A A' φ)
    (hψ : MatchesLagrangians B B' ψ) :
    MatchesLagrangians (A.sum B) (A'.sum B') (φ.sum ψ) := fun v ↦ by
  refine Bordism.mem_summedClasses.trans ((and_congr ?_ ?_).trans Bordism.mem_summedClasses.symm)
  · exact (Bordism.sumFst_interiorMap φ ψ v).symm ▸ hφ _
  · exact (Bordism.sumSnd_interiorMap φ ψ v).symm ▸ hψ _

/-- The disjoint union of two cylinders is the cylinder of the disjoint union. -/
theorem sum_cylinder (φ : Bordism.Iso A.bordism A'.bordism) (ψ : Bordism.Iso B.bordism B'.bordism) :
    IsEquivalent ((cylinder φ).sum (cylinder ψ))
      (cylinder (A := A.sum B) (B := A'.sum B') (φ.sum ψ)) := by
  obtain ⟨F, hF, hb, ht, hi, ho⟩ := CornerBordism.sum_mappingCylinder φ ψ
  exact ⟨F, hF, hb, ht, hi, ho, fun p ↦ by rcases p with p | p <;> rfl⟩

/-- The disjoint union of two identity cylinders is the identity cylinder. -/
theorem idCylinder_sum (A : SignatureBordism X Y) (B : SignatureBordism X' Y') :
    IsEquivalent ((idCylinder A).sum (idCylinder B)) (idCylinder (A.sum B)) := by
  have h := sum_cylinder (Bordism.Iso.refl A.bordism) (Bordism.Iso.refl B.bordism)
  rw [Bordism.Iso.sum_refl_refl] at h
  exact h

/-- The correction on a composite of disjoint unions is the sum of the corrections of the parts. -/
theorem gluingDefect_sum (M₁ : CornerBordism A.bordism A'.bordism)
    (M₂ : CornerBordism A'.bordism A''.bordism) (N₁ : CornerBordism B.bordism B'.bordism)
    (N₂ : CornerBordism B'.bordism B''.bordism)
    (c : ConnectedComponents ((M₁.sum N₁).vgluing (M₂.sum N₂)).Space) :
    let s := {w | ConnectedComponents.mk
      (((M₁.sum N₁).vgluing (M₂.sum N₂)).inl ((M₁.sum N₁).topInclusion w)) = c}
    gluingDefect (A := A.sum B) (B := A'.sum B') (C := A''.sum B'') (M₁.sum N₁) (M₂.sum N₂) c =
      maslovIndex (V := A'.bordism.interiorCohomology) A'.bordism.interiorCupForm
          (relationImage (V := A.bordism.interiorCohomology) (W := A'.bordism.interiorCohomology)
            M₁.interiorRelation A.lagrangian ⊓
            A'.bordism.supportedClasses (A'.bordism.sumLeft B'.bordism ⁻¹' s))
          (A'.lagrangian ⊓ A'.bordism.supportedClasses (A'.bordism.sumLeft B'.bordism ⁻¹' s))
          (relationPreimage (V := A'.bordism.interiorCohomology)
              (W := A''.bordism.interiorCohomology)
            M₂.interiorRelation A''.lagrangian ⊓
            A'.bordism.supportedClasses (A'.bordism.sumLeft B'.bordism ⁻¹' s)) +
        maslovIndex (V := B'.bordism.interiorCohomology) B'.bordism.interiorCupForm
          (relationImage (V := B.bordism.interiorCohomology) (W := B'.bordism.interiorCohomology)
            N₁.interiorRelation B.lagrangian ⊓
            B'.bordism.supportedClasses (A'.bordism.sumRight B'.bordism ⁻¹' s))
          (B'.lagrangian ⊓ B'.bordism.supportedClasses (A'.bordism.sumRight B'.bordism ⁻¹' s))
          (relationPreimage (V := B'.bordism.interiorCohomology)
              (W := B''.bordism.interiorCohomology)
            N₂.interiorRelation B''.lagrangian ⊓
            B'.bordism.supportedClasses (A'.bordism.sumRight B'.bordism ⁻¹' s)) := by
  intro s
  have hs : IsClopen s := (isClopen_discrete
    ({c} : Set (ConnectedComponents ((M₁.sum N₁).vcomp (M₂.sum N₂)).carrier))).preimage
      (ConnectedComponents.continuous_coe.comp
        (((M₁.sum N₁).vgluing (M₂.sum N₂)).continuous_inl.comp
          (M₁.sum N₁).topInclusion.continuous))
  rw [← Bordism.maslovIndex_summedClasses, ← Bordism.summedClasses_inf, ← Bordism.summedClasses_inf,
    ← Bordism.summedClasses_inf, ← Bordism.supportedClasses_sum hs,
    ← CornerBordism.relationImage_sum, ← CornerBordism.relationPreimage_sum]
  rfl

/-- Disjoint union commutes with vertical composition. -/
theorem vcomp_sum_vcomp (M₁ : SignatureCornerBordism A A') (M₂ : SignatureCornerBordism A' A'')
    (N₁ : SignatureCornerBordism B B') (N₂ : SignatureCornerBordism B' B'') :
    IsEquivalent ((M₁.vcomp M₂).sum (N₁.vcomp N₂)) ((M₁.sum N₁).vcomp (M₂.sum N₂)) := by
  refine isEquivalent_of_via (CornerBordism.isEquivalentVia_vcomp_sum_vcomp _ _ _ _) fun c ↦ ?_
  let P₁ := M₁.bordism
  let P₂ := M₂.bordism
  let Q₁ := N₁.bordism
  let Q₂ := N₂.bordism
  let G := (P₁.sum Q₁).vgluing (P₂.sum Q₂)
  let F := (CornerBordism.sumVcompDiffeomorph P₁ P₂ Q₁ Q₂).toHomeomorph
  change ConnectedComponents ((P₁.vcomp P₂).sum (Q₁.vcomp Q₂)).carrier at c
  let eF : ConnectedComponents ((P₁.vcomp P₂).sum (Q₁.vcomp Q₂)).carrier →
      ConnectedComponents ((P₁.sum Q₁).vcomp (P₂.sum Q₂)).carrier :=
    F.continuous.connectedComponentsMap
  have hinj : ∀ {a b}, eF a = eF b → a = b := fun h ↦ (connectedComponentsEquiv F).injective h
  let im₁ : ConnectedComponents P₁.carrier → ConnectedComponents (P₁.vcomp P₂).carrier :=
    (P₁.vgluing P₂).continuous_inl.connectedComponentsMap
  let im₂ : ConnectedComponents P₂.carrier → ConnectedComponents (P₁.vcomp P₂).carrier :=
    (P₁.vgluing P₂).continuous_inr.connectedComponentsMap
  let in₁ : ConnectedComponents Q₁.carrier → ConnectedComponents (Q₁.vcomp Q₂).carrier :=
    (Q₁.vgluing Q₂).continuous_inl.connectedComponentsMap
  let in₂ : ConnectedComponents Q₂.carrier → ConnectedComponents (Q₁.vcomp Q₂).carrier :=
    (Q₁.vgluing Q₂).continuous_inr.connectedComponentsMap
  let kM : ConnectedComponents (P₁.vcomp P₂).carrier →
      ConnectedComponents ((P₁.vcomp P₂).sum (Q₁.vcomp Q₂)).carrier :=
    continuous_inl.connectedComponentsMap
  let kN : ConnectedComponents (Q₁.vcomp Q₂).carrier →
      ConnectedComponents ((P₁.vcomp P₂).sum (Q₁.vcomp Q₂)).carrier :=
    continuous_inr.connectedComponentsMap
  let j₁m : ConnectedComponents P₁.carrier → ConnectedComponents (P₁.sum Q₁).carrier :=
    continuous_inl.connectedComponentsMap
  let j₁n : ConnectedComponents Q₁.carrier → ConnectedComponents (P₁.sum Q₁).carrier :=
    continuous_inr.connectedComponentsMap
  let j₂m : ConnectedComponents P₂.carrier → ConnectedComponents (P₂.sum Q₂).carrier :=
    continuous_inl.connectedComponentsMap
  let j₂n : ConnectedComponents Q₂.carrier → ConnectedComponents (P₂.sum Q₂).carrier :=
    continuous_inr.connectedComponentsMap
  let l₁ : ConnectedComponents (P₁.sum Q₁).carrier →
      ConnectedComponents ((P₁.sum Q₁).vcomp (P₂.sum Q₂)).carrier :=
    G.continuous_inl.connectedComponentsMap
  let l₂ : ConnectedComponents (P₂.sum Q₂).carrier →
      ConnectedComponents ((P₁.sum Q₁).vcomp (P₂.sum Q₂)).carrier :=
    G.continuous_inr.connectedComponentsMap
  have em₁ : ∀ a, l₁ (j₁m a) = eF (kM (im₁ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have em₂ : ∀ a, l₂ (j₂m a) = eF (kM (im₂ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have en₁ : ∀ a, l₁ (j₁n a) = eF (kN (in₁ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have en₂ : ∀ a, l₂ (j₂n a) = eF (kN (in₂ a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  have iff_eF : ∀ {x y}, x = eF y → (x = eF c ↔ y = c) := fun e ↦
    ⟨fun h ↦ hinj (e.symm.trans h), fun h ↦ e.trans (congrArg eF h)⟩
  have hgd := gluingDefect_sum (A := A) (A' := A') (A'' := A'') (B := B) (B' := B') (B'' := B'')
    P₁ P₂ Q₁ Q₂ (eF c)
  dsimp only at hgd
  rw [show A'.bordism.sumLeft B'.bordism ⁻¹'
        {w | ConnectedComponents.mk (G.inl ((P₁.sum Q₁).topInclusion w)) = eF c} =
      {w | kM (ConnectedComponents.mk ((P₁.vgluing P₂).inl (P₁.topInclusion w))) = c} from
      Set.ext fun w ↦ iff_eF (em₁ (ConnectedComponents.mk (P₁.topInclusion w))),
    show A'.bordism.sumRight B'.bordism ⁻¹'
        {w | ConnectedComponents.mk (G.inl ((P₁.sum Q₁).topInclusion w)) = eF c} =
      {w | kN (ConnectedComponents.mk ((Q₁.vgluing Q₂).inl (Q₁.topInclusion w))) = c} from
      Set.ext fun w ↦ iff_eF (en₁ (ConnectedComponents.mk (Q₁.topInclusion w))),
    ← sum_gluingDefect P₁ P₂ kM c, ← sum_gluingDefect Q₁ Q₂ kN c] at hgd
  have hV₁ : ∑ᶠ d ∈ {d | l₁ d = eF c}, (M₁.sum N₁).signature d =
      (∑ᶠ a ∈ {a | kM (im₁ a) = c}, M₁.signature a) +
        ∑ᶠ a ∈ {a | kN (in₁ a) = c}, N₁.signature a :=
    (finsum_sum_signature M₁ N₁ l₁ (eF c)).trans (congrArg₂ (· + ·)
      (finsum_mem_congr (Set.ext fun a ↦ iff_eF (em₁ a)) fun _ _ ↦ rfl)
      (finsum_mem_congr (Set.ext fun a ↦ iff_eF (en₁ a)) fun _ _ ↦ rfl))
  have hV₂ : ∑ᶠ d ∈ {d | l₂ d = eF c}, (M₂.sum N₂).signature d =
      (∑ᶠ a ∈ {a | kM (im₂ a) = c}, M₂.signature a) +
        ∑ᶠ a ∈ {a | kN (in₂ a) = c}, N₂.signature a :=
    (finsum_sum_signature M₂ N₂ l₂ (eF c)).trans (congrArg₂ (· + ·)
      (finsum_mem_congr (Set.ext fun a ↦ iff_eF (em₂ a)) fun _ _ ↦ rfl)
      (finsum_mem_congr (Set.ext fun a ↦ iff_eF (en₂ a)) fun _ _ ↦ rfl))
  have hM : ∑ᶠ d ∈ {d | kM d = c}, (M₁.vcomp M₂).signature d =
      ((∑ᶠ a ∈ {a | kM (im₁ a) = c}, M₁.signature a) +
        ∑ᶠ a ∈ {a | kM (im₂ a) = c}, M₂.signature a) -
        ∑ᶠ d ∈ {d | kM d = c}, gluingDefect P₁ P₂ d :=
    (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (congrArg (· - _)
      ((finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
        (finsum_fibre_fibre im₁ kM M₁.signature _) (finsum_fibre_fibre im₂ kM M₂.signature _))))
  have hN : ∑ᶠ d ∈ {d | kN d = c}, (N₁.vcomp N₂).signature d =
      ((∑ᶠ a ∈ {a | kN (in₁ a) = c}, N₁.signature a) +
        ∑ᶠ a ∈ {a | kN (in₂ a) = c}, N₂.signature a) -
        ∑ᶠ d ∈ {d | kN d = c}, gluingDefect Q₁ Q₂ d :=
    (finsum_mem_sub_distrib _ _ (Set.toFinite _)).trans (congrArg (· - _)
      ((finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
        (finsum_fibre_fibre in₁ kN N₁.signature _) (finsum_fibre_fibre in₂ kN N₂.signature _))))
  have hc : ((M₁.vcomp M₂).sum (N₁.vcomp N₂)).signature c =
      (∑ᶠ d ∈ {d | kM d = c}, (M₁.vcomp M₂).signature d) +
        ∑ᶠ d ∈ {d | kN d = c}, (N₁.vcomp N₂).signature d :=
    ((congrArg (fun t ↦ ∑ᶠ a ∈ t, ((M₁.vcomp M₂).sum (N₁.vcomp N₂)).signature a)
      (Set.ofPred_eq_eq_singleton (a := c))).trans finsum_mem_singleton).symm.trans
      (finsum_sum_signature (M₁.vcomp M₂) (N₁.vcomp N₂) id c)
  show ((∑ᶠ d ∈ {d | l₁ d = eF c}, (M₁.sum N₁).signature d) +
      ∑ᶠ d ∈ {d | l₂ d = eF c}, (M₂.sum N₂).signature d) -
    gluingDefect (A := A.sum B) (B := A'.sum B') (C := A''.sum B'') (P₁.sum Q₁) (P₂.sum Q₂)
      (eF c) = ((M₁.vcomp M₂).sum (N₁.vcomp N₂)).signature c
  linarith [hV₁, hV₂, hM, hN, hgd, hc]

variable {U U' : SignatureBordism Y Z} {R R' : SignatureBordism Y' Z'}

/-- The composite of disjoint unions has as Lagrangian the disjoint union of those of the
composites. -/
theorem matchesLagrangians_sumCompSum (A : SignatureBordism X Y) (U : SignatureBordism Y Z)
    (B : SignatureBordism X' Y') (R : SignatureBordism Y' Z') :
    MatchesLagrangians ((A.comp U).sum (B.comp R)) ((A.sum B).comp (U.sum R))
      (Bordism.Iso.sumCompSum A.bordism U.bordism B.bordism R.bordism) := fun v ↦ by
  let φ := Bordism.Iso.sumCompSum A.bordism U.bordism B.bordism R.bordism
  let f : C(((A.bordism.comp U.bordism).sum (B.bordism.comp R.bordism)).carrier,
      ((A.bordism.sum B.bordism).comp (U.bordism.sum R.bordism)).carrier) :=
    ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩
  let l := (A.bordism.sum B.bordism).compLeft (U.bordism.sum R.bordism)
  let r := (A.bordism.sum B.bordism).compRight (U.bordism.sum R.bordism)
  have e : ∀ {T₁ T₂ T₃ : Type} [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace T₃]
      (g : C(T₁, T₂)) (h : C(T₂,
          ((A.bordism.comp U.bordism).sum (B.bordism.comp R.bordism)).carrier))
      (g' : C(T₁, T₃)) (h' : C(T₃, ((A.bordism.sum B.bordism).comp
        (U.bordism.sum R.bordism)).carrier)), (f.comp h).comp g = h'.comp g' →
      RealFirstCohomology.map g (RealFirstCohomology.map h (RealFirstCohomology.map f v.1)) =
        RealFirstCohomology.map g' (RealFirstCohomology.map h' v.1) := fun g h g' h' q ↦
    (RealFirstCohomology.map_map h g _).trans ((RealFirstCohomology.map_map f (h.comp g) _).trans
      ((congrArg (fun k ↦ RealFirstCohomology.map k v.1) q).trans
        (RealFirstCohomology.map_map h' g' _).symm))
  show φ.interiorMap v ∈ (A.bordism.comp U.bordism).summedClasses (B.bordism.comp R.bordism)
      (A.bordism.gluedClasses U.bordism A.lagrangian U.lagrangian)
      (B.bordism.gluedClasses R.bordism B.lagrangian R.lagrangian) ↔
    v ∈ (A.bordism.sum B.bordism).gluedClasses (U.bordism.sum R.bordism)
      (A.bordism.summedClasses B.bordism A.lagrangian B.lagrangian)
      (U.bordism.summedClasses R.bordism U.lagrangian R.lagrangian)
  simp only [Bordism.mem_summedClasses, Bordism.mem_gluedClasses]
  constructor
  · rintro ⟨⟨⟨p, hp, ep⟩, q, hq, eq⟩, ⟨p', hp', ep'⟩, q', hq', eq'⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨w, rfl, rfl⟩ := Bordism.exists_sum_interior p p'
      exact ⟨w, ⟨hp, hp'⟩, RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap
        (ep.trans (e _ _ (A.bordism.sumLeft B.bordism) l rfl))
        (ep'.trans (e _ _ (A.bordism.sumRight B.bordism) l rfl))⟩
    · obtain ⟨w, rfl, rfl⟩ := Bordism.exists_sum_interior q q'
      exact ⟨w, ⟨hq, hq'⟩, RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap
        (eq.trans (e _ _ (U.bordism.sumLeft R.bordism) r rfl))
        (eq'.trans (e _ _ (U.bordism.sumRight R.bordism) r rfl))⟩
  · rintro ⟨⟨p, ⟨hp, hp'⟩, ep⟩, q, ⟨hq, hq'⟩, eq⟩
    exact ⟨⟨⟨_, hp, (congrArg (RealFirstCohomology.map _) ep).trans (e _ _ _ l rfl).symm⟩,
        _, hq, (congrArg (RealFirstCohomology.map _) eq).trans (e _ _ _ r rfl).symm⟩,
      ⟨_, hp', (congrArg (RealFirstCohomology.map _) ep).trans (e _ _ _ l rfl).symm⟩,
      _, hq', (congrArg (RealFirstCohomology.map _) eq).trans (e _ _ _ r rfl).symm⟩

/-- Disjoint union commutes with horizontal composition, along the identification of the composite
of disjoint unions with the disjoint union of composites. -/
theorem hcomp_sum_hcomp (M : SignatureCornerBordism A A') (M' : SignatureCornerBordism B B')
    (N : SignatureCornerBordism U U') (N' : SignatureCornerBordism R R') :
    IsEquivalent ((M.hcomp N).sum (M'.hcomp N'))
      ((precomp (A := (A.comp U).sum (B.comp R)) (B := (A.sum B).comp (U.sum R))
          (Bordism.Iso.sumCompSum A.bordism U.bordism B.bordism R.bordism)
          ((M.sum M').hcomp (N.sum N'))).postcomp (C := (A'.comp U').sum (B'.comp R'))
        (Bordism.Iso.sumCompSum A'.bordism U'.bordism B'.bordism R'.bordism).symm) := by
  obtain ⟨f, hf, hl, hr, hl', hr'⟩ := CornerBordism.exists_isEquivalentVia_hcomp_sum_hcomp
    M.bordism M'.bordism N.bordism N'.bordism
  refine isEquivalent_of_via hf fun c ↦ ?_
  change ConnectedComponents ((M.bordism.hcomp N.bordism).sum
    (M'.bordism.hcomp N'.bordism)).carrier at c
  have hfi : Function.Injective f := by
    obtain ⟨F, -, -, -, -, -, h⟩ := hf
    intro a b e
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (connectedComponentsEquiv F.toHomeomorph).injective ((h a).trans (e.trans (h b).symm))
  let G := (M.bordism.sum M'.bordism).hgluing (N.bordism.sum N'.bordism)
  let kM : ConnectedComponents (M.bordism.hcomp N.bordism).carrier →
      ConnectedComponents ((M.bordism.hcomp N.bordism).sum (M'.bordism.hcomp N'.bordism)).carrier :=
    continuous_inl.connectedComponentsMap
  let kN : ConnectedComponents (M'.bordism.hcomp N'.bordism).carrier →
      ConnectedComponents ((M.bordism.hcomp N.bordism).sum (M'.bordism.hcomp N'.bordism)).carrier :=
    continuous_inr.connectedComponentsMap
  have iff_f : ∀ {x y}, x = f y → (x = f c ↔ y = c) := fun e ↦
    ⟨fun h ↦ hfi (e.symm.trans h), fun h ↦ e.trans (congrArg f h)⟩
  let l₁ : ConnectedComponents (M.bordism.sum M'.bordism).carrier →
      ConnectedComponents ((M.bordism.sum M'.bordism).hcomp (N.bordism.sum N'.bordism)).carrier :=
    G.continuous_inl.connectedComponentsMap
  let l₂ : ConnectedComponents (N.bordism.sum N'.bordism).carrier →
      ConnectedComponents ((M.bordism.sum M'.bordism).hcomp (N.bordism.sum N'.bordism)).carrier :=
    G.continuous_inr.connectedComponentsMap
  have em₁ : ∀ a, l₁ ((continuous_inl (Y := M'.bordism.carrier)).connectedComponentsMap a) =
      f (kM ((M.bordism.hgluing N.bordism).continuous_inl.connectedComponentsMap a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact (hl q).symm
  have em₂ : ∀ a, l₂ ((continuous_inl (Y := N'.bordism.carrier)).connectedComponentsMap a) =
      f (kM ((M.bordism.hgluing N.bordism).continuous_inr.connectedComponentsMap a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact (hr q).symm
  have en₁ : ∀ a, l₁ ((continuous_inr (X := M.bordism.carrier)).connectedComponentsMap a) =
      f (kN ((M'.bordism.hgluing N'.bordism).continuous_inl.connectedComponentsMap a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact (hl' q).symm
  have en₂ : ∀ a, l₂ ((continuous_inr (X := N.bordism.carrier)).connectedComponentsMap a) =
      f (kN ((M'.bordism.hgluing N'.bordism).continuous_inr.connectedComponentsMap a)) := fun a ↦ by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe a
    exact (hr' q).symm
  have hV₁ : ∑ᶠ d ∈ {d | l₁ d = f c}, (M.sum M').signature d =
      (∑ᶠ a ∈ {a | kM ((M.bordism.hgluing N.bordism).continuous_inl.connectedComponentsMap a) = c},
        M.signature a) +
      ∑ᶠ a ∈ {a | kN ((M'.bordism.hgluing N'.bordism).continuous_inl.connectedComponentsMap a) = c},
        M'.signature a :=
    (finsum_sum_signature M M' l₁ (f c)).trans (congrArg₂ (· + ·)
      (finsum_mem_congr (Set.ext fun a ↦ iff_f (em₁ a)) fun _ _ ↦ rfl)
      (finsum_mem_congr (Set.ext fun a ↦ iff_f (en₁ a)) fun _ _ ↦ rfl))
  have hV₂ : ∑ᶠ d ∈ {d | l₂ d = f c}, (N.sum N').signature d =
      (∑ᶠ a ∈ {a | kM ((M.bordism.hgluing N.bordism).continuous_inr.connectedComponentsMap a) = c},
        N.signature a) +
      ∑ᶠ a ∈ {a | kN ((M'.bordism.hgluing N'.bordism).continuous_inr.connectedComponentsMap a) = c},
        N'.signature a :=
    (finsum_sum_signature N N' l₂ (f c)).trans (congrArg₂ (· + ·)
      (finsum_mem_congr (Set.ext fun a ↦ iff_f (em₂ a)) fun _ _ ↦ rfl)
      (finsum_mem_congr (Set.ext fun a ↦ iff_f (en₂ a)) fun _ _ ↦ rfl))
  have hM : ∑ᶠ d ∈ {d | kM d = c}, (M.hcomp N).signature d =
      (∑ᶠ a ∈ {a | kM ((M.bordism.hgluing N.bordism).continuous_inl.connectedComponentsMap a) = c},
        M.signature a) +
      ∑ᶠ a ∈ {a | kM ((M.bordism.hgluing N.bordism).continuous_inr.connectedComponentsMap a) = c},
        N.signature a :=
    (finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
      (finsum_fibre_fibre _ kM M.signature _) (finsum_fibre_fibre _ kM N.signature _))
  have hN : ∑ᶠ d ∈ {d | kN d = c}, (M'.hcomp N').signature d =
      (∑ᶠ a ∈ {a | kN ((M'.bordism.hgluing
          N'.bordism).continuous_inl.connectedComponentsMap a) = c},
        M'.signature a) +
      ∑ᶠ a ∈ {a | kN ((M'.bordism.hgluing N'.bordism).continuous_inr.connectedComponentsMap a) = c},
        N'.signature a :=
    (finsum_mem_add_distrib (Set.toFinite _)).trans (congrArg₂ (· + ·)
      (finsum_fibre_fibre _ kN M'.signature _) (finsum_fibre_fibre _ kN N'.signature _))
  have hc : ((M.hcomp N).sum (M'.hcomp N')).signature c =
      (∑ᶠ d ∈ {d | kM d = c}, (M.hcomp N).signature d) +
        ∑ᶠ d ∈ {d | kN d = c}, (M'.hcomp N').signature d :=
    ((congrArg (fun t ↦ ∑ᶠ a ∈ t, ((M.hcomp N).sum (M'.hcomp N')).signature a)
      (Set.ofPred_eq_eq_singleton (a := c))).trans finsum_mem_singleton).symm.trans
      (finsum_sum_signature (M.hcomp N) (M'.hcomp N') id c)
  show (∑ᶠ d ∈ {d | l₁ d = f c}, (M.sum M').signature d) +
      ∑ᶠ d ∈ {d | l₂ d = f c}, (N.sum N').signature d =
    ((M.hcomp N).sum (M'.hcomp N')).signature c
  linarith [hV₁, hV₂, hM, hN, hc]

end SignatureCornerBordism

end Canon

end
