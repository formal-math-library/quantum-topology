import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderTriple
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.MappingCylinderComp
import Canon.Other.Proofs.TQFT.CornerBordism.Sum
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Laws of the disjoint union of bordisms with corners

Disjoint union respects equivalence, sends mapping cylinders to mapping cylinders, identities to
identities, and commutes with both compositions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Manifold.CollarGluing.FaceData

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ E₀ H₀}
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] [IsManifold J₀ ∞ Y₀] [CompactSpace Y₀]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) A]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ A] [TopologicalSpace B]
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) B] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ B]
  [CompactSpace A] [CompactSpace B]
  {Y₀' : Type*} [TopologicalSpace Y₀'] [ChartedSpace H₀ Y₀'] [IsManifold J₀ ∞ Y₀']
  [CompactSpace Y₀']
  {A' B' : Type*} [TopologicalSpace A'] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) A']
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ A'] [TopologicalSpace B']
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) B'] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ B']
  [CompactSpace A'] [CompactSpace B']
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y']
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y']
  {M N M' N' : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N] [TopologicalSpace M']
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M']
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M'] [TopologicalSpace N']
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N']
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N']
  {G₀ : CollarGluing J₀ Y₀ A B} {K₀ : CollarGluing J₀ Y₀' A' B'}
  {G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N} {G' : CollarGluing (J₀.prod (𝓡∂ 1)) Y' M' N'}
  (D : FaceData G₀ G) (D' : FaceData K₀ G')

/-- A map of glued manifolds over a map of glued faces, compatible with the faces, carries the
collar of one glued face into that of the other near the zero section. -/
theorem eventually_collar_map {F : G.Space → G'.Space} {ι : G₀.Space → K₀.Space}
    {i₀ : A → A'} {j₀ : B → B'} {i : M → M'} {j : N → N'}
    (hιl : ∀ a, ι (G₀.inl a) = K₀.inl (i₀ a)) (hιr : ∀ b, ι (G₀.inr b) = K₀.inr (j₀ b))
    (hl : ∀ w, F (G.inl w) = G'.inl (i w)) (hr : ∀ w, F (G.inr w) = G'.inr (j w))
    (h₁ : ∀ a t, i (D.face₁ (a, t)) = D'.face₁ (i₀ a, t))
    (h₂ : ∀ b t, j (D.face₂ (b, t)) = D'.face₂ (j₀ b, t)) (q : G₀.Space) :
    ∀ᶠ p in 𝓝 (q, 0), F (D.collar p) = D'.collar (ι p.1, p.2) := by
  filter_upwards [Bordism.eventually_halfLineCoord_lt q
      (show 0 < D.width / 8 by linarith [D.width_pos]),
    Bordism.eventually_halfLineCoord_lt q
      (show 0 < D'.width / 8 by linarith [D'.width_pos])] with p hp hp'
  obtain ⟨r, t⟩ := p
  rcases G₀.exists_inl_or_inr r with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [D.collar_inl_of_le hp.le, hl, h₁, hιl]
    exact (D'.collar_inl_of_le hp'.le).symm
  · rw [D.collar_inr_of_le hp.le, hr, h₂, hιr]
    exact (D'.collar_inr_of_le hp'.le).symm

end Canon.Manifold.CollarGluing.FaceData

namespace Canon.Bordism.Iso

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d} {W W' : Bordism X Y}
  {V V' : Bordism X' Y'}

/-- The disjoint union of two diffeomorphisms of bordisms relative to the boundary. -/
def sum (φ : Iso W W') (ψ : Iso V V') : Iso (W.sum V) (W'.sum V') where
  toDiffeomorph := φ.toDiffeomorph.sumCongr ψ.toDiffeomorph
  isOrientationPreserving := φ.isOrientationPreserving.sumMap ψ.isOrientationPreserving
    (φ.toDiffeomorph.mdifferentiable (by simp)) (ψ.toDiffeomorph.mdifferentiable (by simp))
  inCollar_eq := by
    rintro (x | x)
    · exact Manifold.eventually_nhds_inl_prod
        ((φ.inCollar_eq x).mono fun _ h ↦ congrArg Sum.inl h)
    · exact Manifold.eventually_nhds_inr_prod
        ((ψ.inCollar_eq x).mono fun _ h ↦ congrArg Sum.inr h)
  outCollar_eq := by
    rintro (y | y)
    · exact Manifold.eventually_nhds_inl_prod
        ((φ.outCollar_eq y).mono fun _ h ↦ congrArg Sum.inl h)
    · exact Manifold.eventually_nhds_inr_prod
        ((ψ.outCollar_eq y).mono fun _ h ↦ congrArg Sum.inr h)

/-- The disjoint union of two identities is the identity. -/
theorem sum_refl_refl (W : Bordism X Y) (V : Bordism X' Y') :
    (refl W).sum (refl V) = refl (W.sum V) :=
  Iso.ext fun p ↦ by rcases (p : W.carrier ⊕ V.carrier) with w | v <;> rfl

/-- The composite of disjoint unions is the disjoint union of composites. -/
def sumCompSum {Z Z' : ClosedOrientedManifold d} (W : Bordism X Y) (U : Bordism Y Z)
    (V : Bordism X' Y') (R : Bordism Y' Z') :
    Iso ((W.comp U).sum (V.comp R)) ((W.sum V).comp (U.sum R)) :=
  have h : Manifold.CollarGluing.SumData (W.gluing U) (V.gluing R)
      ((W.sum V).gluing (U.sum R)) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  { toDiffeomorph := h.diffeomorph
    isOrientationPreserving := h.isOrientationPreserving_diffeomorph
      (a₁ := W.isOrientationPreserving_gluing₁ U) (a₂ := W.isOrientationReversing_gluing₂ U)
      (b₁ := V.isOrientationPreserving_gluing₁ R) (b₂ := V.isOrientationReversing_gluing₂ R)
      (c₁ := (W.sum V).isOrientationPreserving_gluing₁ (U.sum R))
      (c₂ := (W.sum V).isOrientationReversing_gluing₂ (U.sum R))
    inCollar_eq := fun _ ↦ Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)
    outCollar_eq := fun _ ↦ Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl) }

end Canon.Bordism.Iso

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d} {W W' W'' : Bordism X Y}
  {V V' V'' : Bordism X' Y'}

/-- Disjoint union respects equivalence. -/
theorem sum_congr {M M' : CornerBordism W W'} {N N' : CornerBordism V V'}
    (hM : IsEquivalent M M') (hN : IsEquivalent N N') : IsEquivalent (M.sum N) (M'.sum N') := by
  obtain ⟨φ, hφ, hb, ht, hi, ho⟩ := hM
  obtain ⟨ψ, hψ, hb', ht', hi', ho'⟩ := hN
  refine ⟨φ.sumCongr ψ,
    hφ.sumMap hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)), ?_, ?_, ?_, ?_⟩
  · rintro (w | w)
    · exact eventually_nhds_inl_prod ((hb w).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_nhds_inr_prod ((hb' w).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro (w | w)
    · exact eventually_nhds_inl_prod ((ht w).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_nhds_inr_prod ((ht' w).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro ⟨x | x, u⟩
    · exact eventually_corner_inl ((hi (x, u)).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_corner_inr ((hi' (x, u)).mono fun _ h ↦ congrArg Sum.inr h)
  · rintro ⟨y | y, u⟩
    · exact eventually_corner_inl ((ho (y, u)).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_corner_inr ((ho' (y, u)).mono fun _ h ↦ congrArg Sum.inr h)

/-- The disjoint union of two mapping cylinders is the mapping cylinder of the disjoint union. -/
theorem sum_mappingCylinder (φ : Bordism.Iso W W') (ψ : Bordism.Iso V V') :
    IsEquivalent ((mappingCylinder_o φ).sum (mappingCylinder_o ψ)) (mappingCylinder_o (φ.sum ψ)) := by
  have hl : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞
      (sumProdMap (id : W.carrier × Icc (0 : ℝ) 1 → _) (id : V.carrier × Icc (0 : ℝ) 1 → _)) :=
    isLocalDiffeomorph_sumProdMap (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
  refine IsEquivalent.symm ⟨hl.diffeomorphOfBijective
      ⟨(isOpenEmbedding_sumProdMap IsOpenEmbedding.id IsOpenEmbedding.id).injective, ?_⟩,
    isOrientationPreserving_sumProdMap (isOrientationPreserving_id _) (isOrientationPreserving_id _)
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph,
    fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · rintro (⟨a, t⟩ | ⟨a, t⟩)
    exacts [⟨(Sum.inl a, t), rfl⟩, ⟨(Sum.inr a, t), rfl⟩]
  all_goals refine Eventually.of_forall ?_
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨⟨a | a, u⟩, t⟩ <;> rfl
  · rintro ⟨⟨a | a, u⟩, t⟩ <;> rfl

/-- The disjoint union of two identities is the identity of the disjoint union. -/
theorem refl_sum_refl (W : Bordism X Y) (V : Bordism X' Y') :
    IsEquivalent ((refl W).sum (refl V)) (refl (W.sum V)) := by
  simpa only [refl, Bordism.Iso.sum_refl_refl] using
    sum_mappingCylinder (Bordism.Iso.refl W) (Bordism.Iso.refl V)

/-- A property of doubled cylinders pulled back to the cylinder along the double. -/
theorem eventually_doubleMap {Z Z' : ClosedOrientedManifold d} (e : Z.carrier → Z'.carrier)
    {C : Type*} {f : Z.doubleGluing.Space × EuclideanHalfSpace 1 → C}
    {g : Z'.doubleGluing.Space × EuclideanHalfSpace 1 → C}
    (h : ∀ q, ∀ᶠ p in 𝓝 (q, 0), f p = g (Z.mapDouble e p.1, p.2))
    (a : Z.carrier × Icc (0 : ℝ) 1) :
    ∀ᶠ q : Z.SideCollar in 𝓝 (a, 0),
      f (Z.cylinderDouble q.1, q.2) = g (Z'.cylinderDouble (e q.1.1, q.1.2), q.2) :=
  (((Z.cylinderDouble.continuous.prodMap continuous_id).tendsto'
    (a, (0 : EuclideanHalfSpace 1)) (Z.cylinderDouble a, 0) rfl).eventually
      (h (Z.cylinderDouble a))).mono fun q hq ↦
        hq.trans (congrArg (fun r ↦ g (r, q.2))
          (Z.cylinderDouble_map e q.1).symm)

/-- The gluing datum of two disjoint unions is the disjoint union of the gluing data. -/
theorem sumData_vgluing (M₁ : CornerBordism W W') (M₂ : CornerBordism W' W'')
    (N₁ : CornerBordism V V') (N₂ : CornerBordism V' V'') :
    CollarGluing.SumData (M₁.vgluing M₂) (N₁.vgluing N₂) ((M₁.sum N₁).vgluing (M₂.sum N₂)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The disjoint union of two vertical composites is the composite of the disjoint unions. -/
def sumVcompDiffeomorph (M₁ : CornerBordism W W') (M₂ : CornerBordism W' W'')
    (N₁ : CornerBordism V V') (N₂ : CornerBordism V' V'') :
    ((M₁.vcomp M₂).sum (N₁.vcomp N₂)).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
      ((M₁.sum N₁).vcomp (M₂.sum N₂)).carrier :=
  (sumData_vgluing M₁ M₂ N₁ N₂).diffeomorph

/-- Disjoint union commutes with vertical composition, each piece going to itself. -/
theorem isEquivalentVia_vcomp_sum_vcomp (M₁ : CornerBordism W W') (M₂ : CornerBordism W' W'')
    (N₁ : CornerBordism V V') (N₂ : CornerBordism V' V'') :
    IsEquivalentVia ((M₁.vcomp M₂).sum (N₁.vcomp N₂)) ((M₁.sum N₁).vcomp (M₂.sum N₂))
      (sumVcompDiffeomorph M₁ M₂ N₁ N₂).continuous.connectedComponentsMap := by
  have h := sumData_vgluing M₁ M₂ N₁ N₂
  refine ⟨h.diffeomorph, h.isOrientationPreserving_diffeomorph
      (a₁ := M₁.isOrientationPreserving_vgluing₁ M₂) (a₂ := M₁.isOrientationReversing_vgluing₂ M₂)
      (b₁ := N₁.isOrientationPreserving_vgluing₁ N₂) (b₂ := N₁.isOrientationReversing_vgluing₂ N₂)
      (c₁ := (M₁.sum N₁).isOrientationPreserving_vgluing₁ (M₂.sum N₂))
      (c₂ := (M₁.sum N₁).isOrientationReversing_vgluing₂ (M₂.sum N₂)),
    fun w ↦ Eventually.of_forall ?_, fun w ↦ Eventually.of_forall ?_, ?_, ?_, fun _ ↦ rfl⟩
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨x | x, u⟩
    · exact eventually_corner_inl (eventually_doubleMap (Z' := X.disjointUnion X') Sum.inl
        (fun q ↦ (inFace M₁ M₂).eventually_collar_map (inFace (M₁.sum N₁) (M₂.sum N₂))
          (F := fun p ↦ h.diffeomorph (Sum.inl p)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q) (x, u))
    · exact eventually_corner_inr (eventually_doubleMap (Z' := X.disjointUnion X') Sum.inr
        (fun q ↦ (inFace N₁ N₂).eventually_collar_map (inFace (M₁.sum N₁) (M₂.sum N₂))
          (F := fun p ↦ h.diffeomorph (Sum.inr p)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q) (x, u))
  · rintro ⟨y | y, u⟩
    · exact eventually_corner_inl (eventually_doubleMap (Z' := Y.disjointUnion Y') Sum.inl
        (fun q ↦ (outFace M₁ M₂).eventually_collar_map (outFace (M₁.sum N₁) (M₂.sum N₂))
          (F := fun p ↦ h.diffeomorph (Sum.inl p)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q) (y, u))
    · exact eventually_corner_inr (eventually_doubleMap (Z' := Y.disjointUnion Y') Sum.inr
        (fun q ↦ (outFace N₁ N₂).eventually_collar_map (outFace (M₁.sum N₁) (M₂.sum N₂))
          (F := fun p ↦ h.diffeomorph (Sum.inr p)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q) (y, u))

/-- Disjoint union commutes with vertical composition. -/
theorem vcomp_sum_vcomp (M₁ : CornerBordism W W') (M₂ : CornerBordism W' W'')
    (N₁ : CornerBordism V V') (N₂ : CornerBordism V' V'') :
    IsEquivalent ((M₁.vcomp M₂).sum (N₁.vcomp N₂)) ((M₁.sum N₁).vcomp (M₂.sum N₂)) :=
  (isEquivalentVia_vcomp_sum_vcomp M₁ M₂ N₁ N₂).isEquivalent

/-- The seam of a horizontal composite of disjoint unions, split into the two seams. -/
def sumHgluing {Z Z' : ClosedOrientedManifold d} {U U' : Bordism Y Z} {R R' : Bordism Y' Z'}
    (M : CornerBordism W W') (M' : CornerBordism V V') (N : CornerBordism U U')
    (N' : CornerBordism R R') :
    CollarGluing (collarModel d)
      ((Y.carrier × Icc (0 : ℝ) 1) ⊕ (Y'.carrier × Icc (0 : ℝ) 1))
      (M.carrier ⊕ M'.carrier) (N.carrier ⊕ N'.carrier) where
  collar₁ := sumProdMap M.outSide M'.outSide
  collar₂ := sumProdMap N.inSide N'.inSide
  injective₁ :=
    (isOpenEmbedding_sumProdMap M.isOpenEmbedding_outSide M'.isOpenEmbedding_outSide).injective
  injective₂ :=
    (isOpenEmbedding_sumProdMap N.isOpenEmbedding_inSide N'.isOpenEmbedding_inSide).injective
  isLocalDiffeomorph₁ :=
    isLocalDiffeomorph_sumProdMap M.isLocalDiffeomorph_outSide M'.isLocalDiffeomorph_outSide
  isLocalDiffeomorph₂ :=
    isLocalDiffeomorph_sumProdMap N.isLocalDiffeomorph_inSide N'.isLocalDiffeomorph_inSide
  isClosed₁ := (isCompact_range
    ((isOpenEmbedding_sumProdMap M.isOpenEmbedding_outSide
      M'.isOpenEmbedding_outSide).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ := (isCompact_range
    ((isOpenEmbedding_sumProdMap N.isOpenEmbedding_inSide
      N'.isOpenEmbedding_inSide).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

open Bordism.Iso in
/-- Disjoint union commutes with horizontal composition, along the identification of the
composite of disjoint unions with the disjoint union of composites, each piece going to itself. -/
theorem exists_isEquivalentVia_hcomp_sum_hcomp {Z Z' : ClosedOrientedManifold d}
    {U U' : Bordism Y Z} {R R' : Bordism Y' Z'} (M : CornerBordism W W')
    (M' : CornerBordism V V') (N : CornerBordism U U') (N' : CornerBordism R R') :
    ∃ f, IsEquivalentVia ((M.hcomp N).sum (M'.hcomp N'))
        ((((M.sum M').hcomp (N.sum N')).precomp (sumCompSum W U V R)).postcomp
          (sumCompSum W' U' V' R').symm) f ∧
      (∀ w, f (ConnectedComponents.mk (Sum.inl ((M.hgluing N).inl w))) =
        ConnectedComponents.mk (((M.sum M').hgluing (N.sum N')).inl (Sum.inl w))) ∧
      (∀ w, f (ConnectedComponents.mk (Sum.inl ((M.hgluing N).inr w))) =
        ConnectedComponents.mk (((M.sum M').hgluing (N.sum N')).inr (Sum.inl w))) ∧
      (∀ w, f (ConnectedComponents.mk (Sum.inr ((M'.hgluing N').inl w))) =
        ConnectedComponents.mk (((M.sum M').hgluing (N.sum N')).inl (Sum.inr w))) ∧
      ∀ w, f (ConnectedComponents.mk (Sum.inr ((M'.hgluing N').inr w))) =
        ConnectedComponents.mk (((M.sum M').hgluing (N.sum N')).inr (Sum.inr w)) := by
  let S := sumHgluing M M' N N'
  have hR : CollarGluing.IsReparam ((M.sum M').hgluing (N.sum N')) S (sumCylinder Y Y') :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS : CollarGluing.SumData (M.hgluing N) (M'.hgluing N') S :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  let oS : ManifoldOrientation (cornerModel d)
      (((Y.carrier × Icc (0 : ℝ) 1) ⊕ (Y'.carrier × Icc (0 : ℝ) 1)) × EuclideanHalfSpace 1) :=
    (Y.cylinderOrientation.sum Y'.cylinderOrientation).prod (ManifoldOrientation.halfSpace 1)
  have c₁ : IsOrientationPreserving oS (M.orientation.sum M'.orientation) S.collar₁ :=
    isOrientationPreserving_sumProdMap M.isOrientationPreserving_outSide
      M'.isOrientationPreserving_outSide M.isLocalDiffeomorph_outSide M'.isLocalDiffeomorph_outSide
  have c₂ : IsOrientationReversing oS (N.orientation.sum N'.orientation) S.collar₂ := by
    unfold IsOrientationReversing
    rw [ManifoldOrientation.neg_sum]
    exact isOrientationPreserving_sumProdMap N.isOrientationReversing_inSide
      N'.isOrientationReversing_inSide N.isLocalDiffeomorph_inSide N'.isLocalDiffeomorph_inSide
  let e : ((M.sum M').hgluing (N.sum N')).Space ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ S.Space :=
    hR.diffeomorph
  let F := hS.diffeomorph.trans e.symm
  have hl : ∀ w, F (Sum.inl ((M.hgluing N).inl w)) =
      ((M.sum M').hgluing (N.sum N')).inl (Sum.inl w) := fun w ↦
    e.symm_apply_eq.2 rfl
  have hr : ∀ w, F (Sum.inl ((M.hgluing N).inr w)) =
      ((M.sum M').hgluing (N.sum N')).inr (Sum.inl w) := fun w ↦
    e.symm_apply_eq.2 rfl
  have hl' : ∀ w, F (Sum.inr ((M'.hgluing N').inl w)) =
      ((M.sum M').hgluing (N.sum N')).inl (Sum.inr w) := fun w ↦
    e.symm_apply_eq.2 rfl
  have hr' : ∀ w, F (Sum.inr ((M'.hgluing N').inr w)) =
      ((M.sum M').hgluing (N.sum N')).inr (Sum.inr w) := fun w ↦
    e.symm_apply_eq.2 rfl
  refine ⟨F.continuous.connectedComponentsMap, ⟨F, ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl⟩,
    fun w ↦ congrArg ConnectedComponents.mk (hl w), fun w ↦ congrArg ConnectedComponents.mk (hr w),
    fun w ↦ congrArg ConnectedComponents.mk (hl' w),
    fun w ↦ congrArg ConnectedComponents.mk (hr' w)⟩
  · have he : IsOrientationPreserving ((M.sum M').hcompOrientation (N.sum N'))
        (S.orientation c₁ c₂) e :=
      hR.isOrientationPreserving_diffeomorph
        (a₁ := (M.sum M').isOrientationPreserving_outSide)
        (a₂ := (N.sum N').isOrientationReversing_inSide)
        (b₁ := c₁) (b₂ := c₂)
    exact he.symm_diffeomorph.comp
      (hS.isOrientationPreserving_diffeomorph
        (a₁ := M.isOrientationPreserving_outSide) (a₂ := N.isOrientationReversing_inSide)
        (b₁ := M'.isOrientationPreserving_outSide) (b₂ := N'.isOrientationReversing_inSide)
        (c₁ := c₁) (c₂ := c₂))
      (e.symm.mdifferentiable (by simp)) (hS.diffeomorph.mdifferentiable (by simp))
  · rintro (q | q)
    · exact eventually_nhds_inl_prod ((botFace M N).eventually_collar_map
        (botFace (M.sum M') (N.sum N')) (F := F ∘ Sum.inl)
        (ι := fun p ↦ (sumCompSum W U V R).toDiffeomorph (Sum.inl p))
        (fun _ ↦ rfl) (fun _ ↦ rfl) hl hr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q)
    · exact eventually_nhds_inr_prod ((botFace M' N').eventually_collar_map
        (botFace (M.sum M') (N.sum N')) (F := F ∘ Sum.inr)
        (ι := fun p ↦ (sumCompSum W U V R).toDiffeomorph (Sum.inr p))
        (fun _ ↦ rfl) (fun _ ↦ rfl) hl' hr' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q)
  · rintro (q | q)
    · exact eventually_nhds_inl_prod ((topFace M N).eventually_collar_map
        (topFace (M.sum M') (N.sum N')) (F := F ∘ Sum.inl)
        (ι := fun p ↦ (sumCompSum W' U' V' R').toDiffeomorph (Sum.inl p))
        (fun _ ↦ rfl) (fun _ ↦ rfl) hl hr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q)
    · exact eventually_nhds_inr_prod ((topFace M' N').eventually_collar_map
        (topFace (M.sum M') (N.sum N')) (F := F ∘ Sum.inr)
        (ι := fun p ↦ (sumCompSum W' U' V' R').toDiffeomorph (Sum.inr p))
        (fun _ ↦ rfl) (fun _ ↦ rfl) hl' hr' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q)
  · rintro ⟨x | x, u⟩
    · exact eventually_corner_inl (Eventually.of_forall fun q ↦ hl (M.inSide q))
    · exact eventually_corner_inr (Eventually.of_forall fun q ↦ hl' (M'.inSide q))
  · rintro ⟨z | z, u⟩
    · exact eventually_corner_inl (Eventually.of_forall fun q ↦ hr (N.outSide q))
    · exact eventually_corner_inr (Eventually.of_forall fun q ↦ hr' (N'.outSide q))

open Bordism.Iso in
/-- Disjoint union commutes with horizontal composition, along the identification of the
composite of disjoint unions with the disjoint union of composites. -/
theorem hcomp_sum_hcomp {Z Z' : ClosedOrientedManifold d} {U U' : Bordism Y Z}
    {R R' : Bordism Y' Z'} (M : CornerBordism W W') (M' : CornerBordism V V')
    (N : CornerBordism U U') (N' : CornerBordism R R') :
    IsEquivalent ((M.hcomp N).sum (M'.hcomp N'))
      ((((M.sum M').hcomp (N.sum N')).precomp (sumCompSum W U V R)).postcomp
        (sumCompSum W' U' V' R').symm) :=
  let ⟨_, h, _⟩ := exists_isEquivalentVia_hcomp_sum_hcomp M M' N N'
  h.isEquivalent

end Canon.CornerBordism
