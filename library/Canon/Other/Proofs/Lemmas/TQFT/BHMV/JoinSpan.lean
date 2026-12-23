import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Reduction
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.SideBySide

/-!
# Side by side fillings span

If the vector of every connected linked filling of a disjoint union of two non-empty surfaces is a
combination of vectors of fillings side by side, then so is every vector of every disjoint union:
the components of a filling are treated one after another, and four fillings regroup.

## Main definitions

* `Canon.bhmvSpace.joinSpan θ P Q`: the span of the vectors of fillings side by side.
* `Canon.bhmvSpace.splitSpan`: the same carried to a surface split into two.

## Main results

* `Canon.bhmvSpace.joinSpan_eq_top`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- A diffeomorphism that carries the range of one inclusion of a piece onto that of another
restricts to the pieces. -/
theorem exists_diffeomorph_of_range {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X Y A B : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
    [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
    [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
    {oX : ManifoldOrientation I X} {oY : ManifoldOrientation I Y}
    {oA : ManifoldOrientation I A} {oB : ManifoldOrientation I B}
    (τ : X ≃ₘ^∞⟮I, I⟯ Y) (hτ : IsOrientationPreserving oX oY τ) {i : A → X} {j : B → Y}
    (hi : IsLocalDiffeomorph I I ∞ i) (hio : IsOrientationPreserving oA oX i) (hii : Injective i)
    (hj : IsLocalDiffeomorph I I ∞ j) (hjo : IsOrientationPreserving oB oY j) (hji : Injective j)
    (h : ∀ x, x ∈ range i ↔ τ x ∈ range j) :
    ∃ f : A ≃ₘ^∞⟮I, I⟯ B, IsOrientationPreserving oA oB f ∧ ∀ a, j (f a) = τ (i a) := by
  choose f hf using fun a => (h (i a)).1 (mem_range_self a)
  have hje : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hj.contMDiff.continuous hji
      hj.isOpenMap
  have hfc : Continuous f := hje.isInducing.continuous_iff.2 <| by
    rw [show j ∘ f = τ ∘ i from funext hf]
    exact τ.continuous.comp hi.contMDiff.continuous
  have hfd : IsLocalDiffeomorph I I ∞ f := fun a => by
    refine (hj (f a)).of_comp hfc.continuousAt ?_
    rw [show j ∘ f = τ ∘ i from funext hf]
    exact (hi a).comp _ _ (τ.isLocalDiffeomorph _)
  have hfb : Bijective f := by
    refine ⟨fun a b e => hii (τ.injective ((hf a).symm.trans ((congrArg j e).trans (hf b)))),
      fun b => ?_⟩
    obtain ⟨a, ha⟩ := (h (τ.symm (j b))).2 ⟨b, (τ.apply_symm_apply _).symm⟩
    exact ⟨a, hji ((hf a).trans (by rw [ha, τ.apply_symm_apply]))⟩
  refine ⟨hfd.diffeomorphOfBijective hfb, fun a => ?_, hf⟩
  show PreservesOrientationAt oA oB f a
  refine PreservesOrientationAt.of_comp_left (g := j) (hjo _) ?_
    (hj.mdifferentiable (by simp) _) (hfd.mdifferentiable (by simp) _)
  rw [show j ∘ f = τ ∘ i from funext hf]
  exact PreservesOrientationAt.comp (g := τ) (f := i) (hτ _) (hio a)
    (τ.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) _)

namespace ExtendedSurface

/-- A surface mapped continuously to two spaces side by side splits into two surfaces. -/
theorem exists_split (S : ExtendedSurface) {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : S.surface.carrier → A ⊕ B} (hg : Continuous g) :
    ∃ (P Q : ExtendedSurface) (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        S.surface.carrier), IsOrientationPreserving (P.disjointUnion Q).surface.orientation
        S.surface.orientation e ∧
      (∀ z, g (e (Sum.inl z)) ∈ range Sum.inl) ∧ ∀ z, g (e (Sum.inr z)) ∈ range Sum.inr := by
  let U : Opens S.surface.carrier := ⟨g ⁻¹' range Sum.inl, isOpen_range_inl.preimage hg⟩
  let V : Opens S.surface.carrier := ⟨g ⁻¹' range Sum.inr, isOpen_range_inr.preimage hg⟩
  have hU : IsClosed (U : Set S.surface.carrier) := isClosed_range_inl.preimage hg
  have hV : IsClosed (V : Set S.surface.carrier) := isClosed_range_inr.preimage hg
  have hUV : IsCompl (U : Set S.surface.carrier) (V : Set S.surface.carrier) :=
    isCompl_range_inl_range_inr.map (BoundedLatticeHom.mk ⟨⟨(g ⁻¹' ·), fun _ _ => preimage_union⟩,
      fun _ _ => preimage_inter⟩ preimage_univ preimage_empty)
  obtain ⟨e, he', he⟩ := S.surface.exists_diffeomorph_parts hU hV hUV
  let A' := S.surface.part U hU
  let B' := S.surface.part V hV
  have := A'.finiteDimensional_realFirstCohomology
  have := B'.finiteDimensional_realFirstCohomology
  obtain ⟨lA, hA⟩ := exists_isLagrangian A'.cupForm_isAlt
  obtain ⟨lB, hB⟩ := exists_isLagrangian B'.cupForm_isAlt
  exact ⟨⟨A', lA, hA⟩, ⟨B', lB, hB⟩, e, he,
    fun z => (congrFun he' (Sum.inl z)).symm ▸ z.2,
    fun z => (congrFun he' (Sum.inr z)).symm ▸ z.2⟩

end ExtendedSurface

namespace bhmvSpace

open LinkedBordism

variable (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ)

/-- The span of the vectors of fillings side by side. -/
def joinSpan (P Q : ExtendedSurface) : Submodule ℂ (bhmvSpace θ (P.disjointUnion Q)) :=
  Submodule.span ℂ (range fun z :
      LinkedBordism ExtendedSurface.empty P × LinkedBordism ExtendedSurface.empty Q =>
    vector θ (z.1.join z.2))

variable {θ} {S P Q A B : ExtendedSurface}
variable (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')

/-- The span of fillings side by side, carried to a surface split into two. -/
def splitSpan (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation
      S.surface.orientation e) : Submodule ℂ (bhmvSpace θ S) :=
  (joinSpan θ P Q).map (map hθ (cylinder e he))

variable (hweight : ∀ n : ℤ, ∃ c : ℂ,
    ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ { W with weight := W.weight + n } = c * θ W)
  {e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  {he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation S.surface.orientation e}

include hθ hweight in
/-- A side by side filling and a join glued to a cylinder have proportional vectors. -/
theorem exists_vector_sideBySide (a : LinkedBordism ExtendedSurface.empty P)
    (b : LinkedBordism ExtendedSurface.empty Q) :
    (∃ c : ℂ, vector θ (sideBySide a b e he) =
        c • vector θ ((a.join b).comp (cylinder e he))) ∧
      ∃ c : ℂ, vector θ ((a.join b).comp (cylinder e he)) =
        c • vector θ (sideBySide a b e he) := by
  have h := vector_congr hθ (isEquivalent_join_comp_cylinder a b e he)
  let x : LinkedBordism ExtendedSurface.empty S :=
    { sideBySide a b e he with weight := ((a.join b).comp (cylinder e he)).weight }
  constructor <;> rw [h]
  · exact exists_vector_eq_smul_of_diffeomorph hθ hweight (x := x) (x' := sideBySide a b e he)
      (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _) (fun _ => rfl)
      ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _))
  · exact exists_vector_eq_smul_of_diffeomorph hθ hweight (x := sideBySide a b e he) (x' := x)
      (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _) (fun _ => rfl)
      ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _))

include hweight in
/-- Side by side fillings lie in the span of a split surface. -/
theorem sideBySide_mem_splitSpan (a : LinkedBordism ExtendedSurface.empty P)
    (b : LinkedBordism ExtendedSurface.empty Q) :
    vector θ (sideBySide a b e he) ∈ splitSpan hθ e he := by
  obtain ⟨c, hc⟩ := (exists_vector_sideBySide hθ hweight (e := e) (he := he) a b).1
  rw [hc, ← map_vector hθ]
  exact Submodule.smul_mem _ c (Submodule.mem_map_of_mem (Submodule.subset_span ⟨(a, b), rfl⟩))

include hweight in
/-- The side by side fillings span the span of a split surface. -/
theorem splitSpan_le {M : Submodule ℂ (bhmvSpace θ S)}
    (h : ∀ a b, vector θ (sideBySide a b e he) ∈ M) : splitSpan hθ e he ≤ M := by
  rw [splitSpan, joinSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := (exists_vector_sideBySide hθ hweight (e := e) (he := he) a b).2
  rw [map_vector, hc]
  exact M.smul_mem c (h a b)

include hweight in
/-- Side by side fillings for a finer splitting that respects the coarser one lie in its span. -/
theorem sideBySide_mem_splitSpan_of_map
    (τ : (A.disjointUnion B).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hτ : IsOrientationPreserving (A.disjointUnion B).surface.orientation S.surface.orientation τ)
    (hA : ∀ z, e.symm (τ (Sum.inl z)) ∈ range Sum.inl)
    (hB : ∀ z, e.symm (τ (Sum.inr z)) ∈ range Sum.inr)
    (a : LinkedBordism ExtendedSurface.empty A) (b : LinkedBordism ExtendedSurface.empty B) :
    vector θ (sideBySide a b τ hτ) ∈ splitSpan hθ e he := by
  have hσ := hτ.trans_diffeomorph he.symm_diffeomorph
  have hiff : ∀ q, q ∈ range Sum.inl ↔ (τ.trans e.symm) q ∈ range Sum.inl := by
    rintro (z | z)
    · exact iff_of_true ⟨z, rfl⟩ (hA z)
    · refine iff_of_false (by simp) fun ⟨p, hp⟩ => ?_
      obtain ⟨q, hq⟩ := hB z
      exact Sum.inl_ne_inr (hp.trans hq.symm)
  have hiff' : ∀ q, q ∈ range Sum.inr ↔ (τ.trans e.symm) q ∈ range Sum.inr := by
    rintro (z | z)
    · refine iff_of_false (by simp) fun ⟨p, hp⟩ => ?_
      obtain ⟨q, hq⟩ := hA z
      exact Sum.inr_ne_inl (hp.trans hq.symm)
    · exact iff_of_true ⟨z, rfl⟩ (hB z)
  obtain ⟨f, hf, hf'⟩ := exists_diffeomorph_of_range (τ.trans e.symm) hσ isLocalDiffeomorph_inl
    (A.surface.orientation.isOrientationPreserving_inl B.surface.orientation) Sum.inl_injective
    isLocalDiffeomorph_inl
    (P.surface.orientation.isOrientationPreserving_inl Q.surface.orientation) Sum.inl_injective
    hiff
  obtain ⟨g, hg, hg'⟩ := exists_diffeomorph_of_range (τ.trans e.symm) hσ isLocalDiffeomorph_inr
    (A.surface.orientation.isOrientationPreserving_inr B.surface.orientation) Sum.inr_injective
    isLocalDiffeomorph_inr
    (P.surface.orientation.isOrientationPreserving_inr Q.surface.orientation) Sum.inr_injective
    hiff'
  obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_diffeomorph hθ hweight
    (x := sideBySide (a.postcomp f hf) (b.postcomp g hg) e he) (x' := sideBySide a b τ hτ)
    (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
    (by
      rintro ⟨s, t⟩
      obtain ⟨q, rfl⟩ := τ.surjective s
      show Manifold.sumProdMap _ _ (e.symm (τ q), t) = Manifold.sumProdMap _ _ (τ.symm (τ q), t)
      rw [τ.symm_apply_apply]
      rcases q with z | z
      · rw [show e.symm (τ (Sum.inl z)) = Sum.inl (f z) from (hf' z).symm]
        simp [Manifold.sumProdMap, postcomp, Bordism.postcomp]
      · rw [show e.symm (τ (Sum.inr z)) = Sum.inr (g z) from (hg' z).symm]
        simp [Manifold.sumProdMap, postcomp, Bordism.postcomp])
    ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _))
  rw [hc]
  exact Submodule.smul_mem _ c (sideBySide_mem_splitSpan hθ hweight _ _)

include hweight in
/-- A filling of a split surface is a side by side filling if one part of the surface is empty. -/
theorem vector_mem_splitSpan_of_isEmpty [IsEmpty Q.surface.carrier]
    (x : LinkedBordism ExtendedSurface.empty S) : vector θ x ∈ splitSpan hθ e he := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨j, hj⟩ := exists_diffeomorph_of_isEmpty ExtendedSurface.empty Q
  let φ := e.symm.trans (Diffeomorph.sumEmpty (𝓡 2) P.surface.carrier
    (M' := Q.surface.carrier) ∞)
  have hφ : IsOrientationPreserving S.surface.orientation P.surface.orientation φ :=
    he.symm_diffeomorph.trans_diffeomorph (isOrientationPreserving_sumEmpty _ _ (by simp))
  let a : LinkedBordism ExtendedSurface.empty P := x.postcomp φ hφ
  let b : LinkedBordism ExtendedSurface.empty Q := cylinder j hj
  have : IsEmpty b.bordism.carrier :=
    inferInstanceAs (IsEmpty (ExtendedSurface.empty.surface.carrier × Icc (0 : ℝ) 1))
  let Φ := Diffeomorph.sumEmpty (collarModel 2) x.bordism.carrier
    (M' := b.bordism.carrier) ∞
  obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_diffeomorph hθ hweight
    (x := sideBySide a b e he) (x' := x) Φ (isOrientationPreserving_sumEmpty _ _ (by simp))
    (by
      rintro ⟨s, t⟩
      obtain ⟨q | q, rfl⟩ := e.surjective s
      · show Φ (Manifold.sumProdMap _ _ (e.symm (e (Sum.inl q)), t)) = _
        rw [e.symm_apply_apply]
        show x.bordism.outCollar (φ.symm q, t) = _
        rfl
      · exact isEmptyElim q)
    (by
      refine (image_support_sum a b (g := Φ) fun q _ => Φ.mdifferentiable (by simp) q).trans ?_
      rw [support_cylinder, image_empty, union_empty]
      exact (image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _))
  rw [hc]
  exact Submodule.smul_mem _ c (sideBySide_mem_splitSpan hθ hweight a b)

include hweight in
/-- The order of the two parts does not matter for the span of a split surface. -/
theorem splitSpan_comm_le
    (h : IsOrientationPreserving (Q.disjointUnion P).surface.orientation S.surface.orientation
      ((Diffeomorph.sumComm (𝓡 2) Q.surface.carrier ∞ P.surface.carrier).trans e)) :
    splitSpan hθ (P := Q) (Q := P)
      ((Diffeomorph.sumComm (𝓡 2) Q.surface.carrier ∞ P.surface.carrier).trans e) h ≤
      splitSpan hθ e he := by
  refine splitSpan_le hθ hweight fun b a => ?_
  let Φ := Diffeomorph.sumComm (collarModel 2) a.bordism.carrier ∞ b.bordism.carrier
  obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_diffeomorph hθ hweight
    (x := sideBySide a b e he) (x' := sideBySide (P := Q) (Q := P) b a _ h) Φ
    (isOrientationPreserving_sumComm _ _)
    (by
      rintro ⟨s, t⟩
      obtain ⟨q, rfl⟩ := e.surjective s
      show Φ (Manifold.sumProdMap _ _ (e.symm (e q), t)) =
        Manifold.sumProdMap _ _ (Sum.swap (e.symm (e q)), t)
      rw [e.symm_apply_apply]
      rcases q with q | q <;> rfl)
    (by
      refine (image_support_sum a b (g := Φ) fun q _ => Φ.mdifferentiable (by simp) q).trans ?_
      refine (union_comm _ _).trans (support_sum b a).symm)
  rw [hc]
  exact Submodule.smul_mem _ c (sideBySide_mem_splitSpan hθ hweight a b)

variable (hfill : ∀ P Q : ExtendedSurface, Nonempty P.surface.carrier →
    Nonempty Q.surface.carrier →
    ∀ x : LinkedBordism ExtendedSurface.empty (P.disjointUnion Q),
      ConnectedSpace x.bordism.carrier → vector θ x ∈ joinSpan θ P Q)

include hweight hfill in
/-- The vector of a connected linked filling lies in the span of every splitting. -/
theorem vector_mem_splitSpan_of_connected [Nonempty P.surface.carrier]
    [Nonempty Q.surface.carrier] (x : LinkedBordism ExtendedSurface.empty S)
    (hx : ConnectedSpace x.bordism.carrier) : vector θ x ∈ splitSpan hθ e he := by
  have hy := hfill P Q inferInstance inferInstance (x.postcomp e.symm he.symm_diffeomorph) hx
  obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_diffeomorph hθ hweight
    (x := { (x.postcomp (T' := P.disjointUnion Q) e.symm he.symm_diffeomorph).postcomp e he with
      weight := ((x.postcomp (T' := P.disjointUnion Q) e.symm he.symm_diffeomorph).comp
        (cylinder e he)).weight })
    (x' := x) (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
    (fun q => congrArg x.bordism.outCollar (Prod.ext (e.apply_symm_apply q.1) rfl))
    ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _))
  rw [hc, ← vector_congr hθ (isEquivalent_comp_cylinder
    (x.postcomp (T' := P.disjointUnion Q) e.symm he.symm_diffeomorph) e he), ← map_vector hθ]
  exact Submodule.smul_mem _ c (Submodule.mem_map_of_mem hy)

omit hθ in
/-- The four parts of two split surfaces regroup. -/
theorem exists_regroup {S₁ S₂ P₁ Q₁ P₂ Q₂ : ExtendedSurface}
    (e₁ : (P₁.disjointUnion Q₁).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁.surface.carrier)
    (h₁ : IsOrientationPreserving (P₁.disjointUnion Q₁).surface.orientation
      S₁.surface.orientation e₁)
    (e₂ : (P₂.disjointUnion Q₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier)
    (h₂ : IsOrientationPreserving (P₂.disjointUnion Q₂).surface.orientation
      S₂.surface.orientation e₂)
    (e₀ : (S₁.disjointUnion S₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he₀ : IsOrientationPreserving (S₁.disjointUnion S₂).surface.orientation
      S.surface.orientation e₀) :
    ∃ τ : ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      IsOrientationPreserving
        ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.orientation
        S.surface.orientation τ ∧
      ∀ q, τ (diffeomorphSumFour (𝓡 2) P₁.surface.carrier Q₁.surface.carrier P₂.surface.carrier
        Q₂.surface.carrier ∞ q) = e₀ (Sum.map e₁ e₂ q) := by
  let σ := diffeomorphSumFour (𝓡 2) P₁.surface.carrier Q₁.surface.carrier P₂.surface.carrier
    Q₂.surface.carrier ∞
  have hσ : IsOrientationPreserving
      ((P₁.surface.orientation.sum P₂.surface.orientation).sum
        (Q₁.surface.orientation.sum Q₂.surface.orientation))
      ((P₁.surface.orientation.sum Q₁.surface.orientation).sum
        (P₂.surface.orientation.sum Q₂.surface.orientation)) σ.symm :=
    (isOrientationPreserving_diffeomorphSumFour (𝓡 2) _ _ _ _ (oA := P₁.surface.orientation)
      (oB := Q₁.surface.orientation) (oC := P₂.surface.orientation)
      (oD := Q₂.surface.orientation)).symm_diffeomorph
  have hs : IsOrientationPreserving
      ((P₁.disjointUnion Q₁).surface.orientation.sum (P₂.disjointUnion Q₂).surface.orientation)
      (S₁.surface.orientation.sum S₂.surface.orientation) (e₁.sumCongr e₂) :=
    h₁.sumMap h₂ (e₁.mdifferentiable (by simp)) (e₂.mdifferentiable (by simp))
  let ρ : ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S₁.disjointUnion S₂).surface.carrier := σ.symm.trans (e₁.sumCongr e₂)
  have hρ : IsOrientationPreserving
      ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.orientation
      (S₁.disjointUnion S₂).surface.orientation ρ :=
    hs.comp hσ ((e₁.sumCongr e₂).mdifferentiable (by simp)) (σ.symm.mdifferentiable (by simp))
  refine ⟨ρ.trans e₀, hρ.trans_diffeomorph he₀, fun q => ?_⟩
  show e₀ (e₁.sumCongr e₂ (σ.symm (σ q))) = _
  rw [σ.symm_apply_apply]
  rfl

include hθ hweight in
/-- Regrouped side by side fillings have proportional vectors. -/
theorem exists_vector_sideBySide_four {S₁ S₂ P₁ Q₁ P₂ Q₂ : ExtendedSurface}
    (a : LinkedBordism ExtendedSurface.empty P₁) (b : LinkedBordism ExtendedSurface.empty Q₁)
    (c : LinkedBordism ExtendedSurface.empty P₂) (d : LinkedBordism ExtendedSurface.empty Q₂)
    {e₁ : (P₁.disjointUnion Q₁).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁.surface.carrier}
    (h₁ : IsOrientationPreserving (P₁.disjointUnion Q₁).surface.orientation
      S₁.surface.orientation e₁)
    {e₂ : (P₂.disjointUnion Q₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    (h₂ : IsOrientationPreserving (P₂.disjointUnion Q₂).surface.orientation
      S₂.surface.orientation e₂)
    {e₀ : (S₁.disjointUnion S₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (he₀ : IsOrientationPreserving (S₁.disjointUnion S₂).surface.orientation
      S.surface.orientation e₀)
    (τ : ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hτ : IsOrientationPreserving
      ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.orientation
      S.surface.orientation τ)
    (hτ' : ∀ q, τ (diffeomorphSumFour (𝓡 2) P₁.surface.carrier Q₁.surface.carrier P₂.surface.carrier
      Q₂.surface.carrier ∞ q) = e₀ (Sum.map e₁ e₂ q)) :
    ∃ k : ℂ, vector θ (sideBySide (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂) e₀ he₀) =
      k • vector θ (sideBySide
        (sideBySide (S := P₁.disjointUnion P₂) a c (Diffeomorph.refl _ _ _)
          (isOrientationPreserving_id _))
        (sideBySide (S := Q₁.disjointUnion Q₂) b d (Diffeomorph.refl _ _ _)
          (isOrientationPreserving_id _)) τ hτ) := by
  obtain ⟨φ, hφ, hφc, hφs⟩ := exists_diffeomorph_sideBySide_four a b c d e₁ h₁ e₂ h₂ e₀ he₀ τ hτ
    hτ'
  refine exists_vector_eq_smul_of_diffeomorph hθ hweight φ.symm hφ.symm_diffeomorph
    (fun q => φ.symm_apply_eq.2 (hφc q).symm) ?_
  rw [← hφs, image_image]
  refine (image_congr fun v _ => ?_).trans (image_id _)
  rw [← tangentMap_comp_at _ (φ.symm.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) _), show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply,
    tangentMap_id]

include hweight in
/-- If the parts of a cut filling lie in the spans of the splittings induced on their surfaces,
then the filling lies in that of the splitting. -/
theorem vector_mem_splitSpan_of_parts {S₁ S₂ P₁ Q₁ P₂ Q₂ : ExtendedSurface}
    {e₀ : (S₁.disjointUnion S₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {he₀ : IsOrientationPreserving (S₁.disjointUnion S₂).surface.orientation
      S.surface.orientation e₀}
    {e₁ : (P₁.disjointUnion Q₁).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁.surface.carrier}
    {h₁ : IsOrientationPreserving (P₁.disjointUnion Q₁).surface.orientation
      S₁.surface.orientation e₁}
    {e₂ : (P₂.disjointUnion Q₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    {h₂ : IsOrientationPreserving (P₂.disjointUnion Q₂).surface.orientation
      S₂.surface.orientation e₂}
    (hP₁ : ∀ z, e.symm (e₀ (Sum.inl (e₁ (Sum.inl z)))) ∈ range Sum.inl)
    (hQ₁ : ∀ z, e.symm (e₀ (Sum.inl (e₁ (Sum.inr z)))) ∈ range Sum.inr)
    (hP₂ : ∀ z, e.symm (e₀ (Sum.inr (e₂ (Sum.inl z)))) ∈ range Sum.inl)
    (hQ₂ : ∀ z, e.symm (e₀ (Sum.inr (e₂ (Sum.inr z)))) ∈ range Sum.inr)
    {x₁ : LinkedBordism ExtendedSurface.empty S₁} {x₂ : LinkedBordism ExtendedSurface.empty S₂}
    (hx₁ : vector θ x₁ ∈ splitSpan hθ e₁ h₁) (hx₂ : vector θ x₂ ∈ splitSpan hθ e₂ h₂) :
    vector θ ((x₁.join x₂).comp (cylinder e₀ he₀)) ∈ splitSpan hθ e he := by
  let L := (joinMap hθ S₁ S₂).compr₂ (map hθ (cylinder e₀ he₀))
  have hL : ∀ a b, L (vector θ a) (vector θ b) =
      vector θ ((a.join b).comp (cylinder e₀ he₀)) := fun a b => by
    simp [L]
  rw [← hL]
  have h : splitSpan hθ e₂ h₂ ≤ (splitSpan hθ e he).comap (L (vector θ x₁)) := by
    refine splitSpan_le hθ hweight fun c d => ?_
    show vector θ x₁ ∈ (splitSpan hθ e he).comap (L.flip (vector θ (sideBySide c d e₂ h₂)))
    refine (splitSpan_le hθ hweight fun a b => ?_) hx₁
    show L (vector θ (sideBySide a b e₁ h₁)) (vector θ (sideBySide c d e₂ h₂)) ∈ splitSpan hθ e he
    rw [hL]
    obtain ⟨k, hk⟩ := (exists_vector_sideBySide hθ hweight (e := e₀) (he := he₀)
      (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂)).2
    rw [hk]
    refine Submodule.smul_mem _ k ?_
    obtain ⟨τ, hτ, hτ'⟩ := exists_regroup e₁ h₁ e₂ h₂ e₀ he₀
    obtain ⟨k', hk'⟩ := exists_vector_sideBySide_four hθ hweight a b c d h₁ h₂ he₀ τ hτ hτ'
    rw [hk']
    refine Submodule.smul_mem _ k' (sideBySide_mem_splitSpan_of_map hθ hweight τ hτ ?_ ?_ _ _)
    · rintro (z | z)
      · exact (hτ' (Sum.inl (Sum.inl z))).symm ▸ hP₁ z
      · exact (hτ' (Sum.inr (Sum.inl z))).symm ▸ hP₂ z
    · rintro (z | z)
      · exact (hτ' (Sum.inl (Sum.inr z))).symm ▸ hQ₁ z
      · exact (hτ' (Sum.inr (Sum.inr z))).symm ▸ hQ₂ z
  exact h hx₂

include hweight hfill in
/-- Every vector lies in the span of every splitting of its surface. -/
theorem vector_mem_splitSpan (x : LinkedBordism ExtendedSurface.empty S) :
    vector θ x ∈ splitSpan hθ e he := by
  induction hn : Nat.card (ConnectedComponents x.bordism.carrier) using Nat.strong_induction_on
    generalizing S P Q with
  | _ n ih =>
  rcases isEmpty_or_nonempty Q.surface.carrier with hQ | hQ
  · exact vector_mem_splitSpan_of_isEmpty hθ hweight x
  rcases isEmpty_or_nonempty P.surface.carrier with hP | hP
  · exact splitSpan_comm_le hθ hweight
      ((isOrientationPreserving_sumComm _ _).trans_diffeomorph he)
      (vector_mem_splitSpan_of_isEmpty hθ hweight x)
  obtain ⟨z₀⟩ : Nonempty x.bordism.carrier :=
    hP.map fun z => x.bordism.outCollar (e (Sum.inl z), 0)
  have := locallyPathConnectedSpace_of_modelWithCorners (collarModel 2) (N := x.bordism.carrier)
  have := finite_connectedComponents x.bordism.carrier
  by_cases hc : connectedComponent z₀ = univ
  · have : ConnectedSpace x.bordism.carrier :=
      connectedSpace_iff_connectedComponent.2 ⟨z₀, hc⟩
    exact vector_mem_splitSpan_of_connected hθ hweight hfill x this
  let U : Opens x.bordism.carrier := ⟨connectedComponent z₀, isOpen_connectedComponent⟩
  let V : Opens x.bordism.carrier :=
    ⟨(connectedComponent z₀)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  obtain ⟨S₁, S₂, x₁, x₂, e₀, he₀, ⟨φ₁⟩, ⟨φ₂⟩, -, -, hx⟩ := x.exists_isEquivalent_parts (U := U)
    (V := V) isClosed_connectedComponent isOpen_connectedComponent.isClosed_compl isCompl_compl
  have hcard : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (φ : X ≃ₜ Y),
      Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) :=
    fun {X Y} _ _ φ => Nat.card_congr
      { toFun := φ.continuous.connectedComponentsMap
        invFun := φ.symm.continuous.connectedComponentsMap
        left_inv := fun q => Quotient.inductionOn' q fun a =>
          congrArg ConnectedComponents.mk (φ.symm_apply_apply a)
        right_inv := fun q => Quotient.inductionOn' q fun a =>
          congrArg ConnectedComponents.mk (φ.apply_symm_apply a) }
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 hc
  have h₁ : Nat.card (ConnectedComponents x₁.bordism.carrier) < n := by
    have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
    have : Subsingleton (ConnectedComponents U) := inferInstance
    rw [hcard φ₁, Nat.card_of_subsingleton (ConnectedComponents.mk ⟨z₀, mem_connectedComponent⟩),
      ← hn]
    have : Nontrivial (ConnectedComponents x.bordism.carrier) := ⟨z, z₀, fun h =>
      hz (ConnectedComponents.coe_eq_coe'.1 h)⟩
    exact Finite.one_lt_card
  have h₂ : Nat.card (ConnectedComponents x₂.bordism.carrier) < n := by
    rw [hcard φ₂, ← hn]
    exact natCard_connectedComponents_compl_lt z₀
  obtain ⟨P₁, Q₁, e₁, he₁, hP₁, hQ₁⟩ := S₁.exists_split (g := fun s => e.symm (e₀ (Sum.inl s)))
    (e.symm.continuous.comp (e₀.continuous.comp continuous_inl))
  obtain ⟨P₂, Q₂, e₂, he₂, hP₂, hQ₂⟩ := S₂.exists_split (g := fun s => e.symm (e₀ (Sum.inr s)))
    (e.symm.continuous.comp (e₀.continuous.comp continuous_inr))
  rw [vector_congr hθ hx]
  exact vector_mem_splitSpan_of_parts hθ hweight hP₁ hQ₁ hP₂ hQ₂
    (ih _ h₁ (e := e₁) (he := he₁) x₁ rfl) (ih _ h₂ (e := e₂) (he := he₂) x₂ rfl)

include hθ hweight hfill in
/-- Fillings side by side span the space of every disjoint union. -/
theorem joinSpan_eq_top (P Q : ExtendedSurface) : joinSpan θ P Q = ⊤ := by
  refine eq_top_iff.2 fun v _ => induction_vector v (fun x => ?_) (zero_mem _)
    (fun _ _ => add_mem) fun c _ => Submodule.smul_mem _ c
  have h := vector_mem_splitSpan hθ hweight hfill (e := Diffeomorph.refl _ _ _)
    (he := isOrientationPreserving_id _) x
  unfold splitSpan at h
  rwa [map_id hθ, Submodule.map_id] at h

include hθ hweight in
/-- For two connected surfaces side by side the links in one connected filling and the fillings
side by side span, as soon as the vectors of connected linked fillings reduce to that filling. -/
theorem linkSpan_sup_joinSpan_eq_top [ConnectedSpace P.surface.carrier]
    [ConnectedSpace Q.surface.carrier]
    (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V)
    (H : WeightedBordism ExtendedSurface.empty (P.disjointUnion Q))
    (hH : ∀ x : LinkedBordism ExtendedSurface.empty (P.disjointUnion Q),
      ConnectedSpace x.bordism.carrier → vector θ x ∈ linkSpan θ H) :
    linkSpan θ H ⊔ joinSpan θ P Q = ⊤ := by
  refine eq_top_iff.2 fun v _ => induction_vector v (fun x => ?_) (zero_mem _)
    (fun _ _ => add_mem) fun c _ => Submodule.smul_mem _ c
  let f : (P.disjointUnion Q).surface.carrier → x.bordism.carrier :=
    fun y => x.bordism.outCollar (y, 0)
  have hf : Continuous f := x.bordism.isOpenEmbedding_outCollar.continuous.comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨p₀⟩ : Nonempty P.surface.carrier := inferInstance
  obtain ⟨q₀⟩ : Nonempty Q.surface.carrier := inferInstance
  have hP : ∀ p, f (Sum.inl p) ∈ connectedComponent (f (Sum.inl p₀)) := fun p =>
    (isPreconnected_range (hf.comp continuous_inl)).subset_connectedComponent ⟨p₀, rfl⟩ ⟨p, rfl⟩
  have hQ : ∀ q, f (Sum.inr q) ∈ connectedComponent (f (Sum.inr q₀)) := fun q =>
    (isPreconnected_range (hf.comp continuous_inr)).subset_connectedComponent ⟨q₀, rfl⟩ ⟨q, rfl⟩
  by_cases h : f (Sum.inr q₀) ∈ connectedComponent (f (Sum.inl p₀))
  · obtain ⟨c, x₀, hx₀, hx⟩ := exists_vector_eq_smul_connected hθ hmul x (f (Sum.inl p₀))
      (Sum.rec hP fun q => connectedComponent_eq h ▸ hQ q)
    rw [hx]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ c (hH x₀ hx₀))
  · have := locallyPathConnectedSpace_of_modelWithCorners (collarModel 2) (N := x.bordism.carrier)
    let C := connectedComponent (f (Sum.inl p₀))
    let U : Opens x.bordism.carrier := ⟨C, isOpen_connectedComponent⟩
    let V : Opens x.bordism.carrier := ⟨Cᶜ, isClosed_connectedComponent.isOpen_compl⟩
    obtain ⟨S₁, S₂, x₁, x₂, e₀, he₀, -, -, hU, hV, hx⟩ := x.exists_isEquivalent_parts (U := U)
      (V := V) isClosed_connectedComponent isOpen_connectedComponent.isClosed_compl isCompl_compl
    have hsplit : vector θ (sideBySide x₁ x₂ e₀ he₀) ∈ splitSpan hθ
        (Diffeomorph.refl (𝓡 2) (P.disjointUnion Q).surface.carrier ∞)
        (isOrientationPreserving_id _) := by
      refine sideBySide_mem_splitSpan_of_map hθ hweight e₀ he₀ (fun z => ?_) (fun z => ?_) x₁ x₂
      · rcases hz : e₀ (Sum.inl z) with p | q
        · exact ⟨p, rfl⟩
        · refine absurd (hU z) fun hm => h ?_
          have hm' : f (Sum.inr q) ∈ C := hz ▸ hm
          exact connectedComponent_eq hm' ▸ connectedComponent_eq (hQ q) ▸ mem_connectedComponent
      · rcases hz : e₀ (Sum.inr z) with p | q
        · exact absurd (hP p) fun hm => hV z (hz.symm ▸ hm)
        · exact ⟨q, rfl⟩
    obtain ⟨c, hc⟩ := (exists_vector_sideBySide hθ hweight (e := e₀) (he := he₀) x₁ x₂).2
    rw [vector_congr hθ hx, hc]
    refine Submodule.mem_sup_right (Submodule.smul_mem _ c ?_)
    unfold splitSpan at hsplit
    rwa [map_id hθ, Submodule.map_id] at hsplit

include hθ hweight hfill in
/-- The space of a disjoint union is finite-dimensional if those of the parts are. -/
theorem finite_disjointUnion [Module.Finite ℂ (bhmvSpace θ P)] [Module.Finite ℂ (bhmvSpace θ Q)] :
    Module.Finite ℂ (bhmvSpace θ (P.disjointUnion Q)) :=
  Module.Finite.of_surjective _
    (surjective_lift_joinMap hθ (fun A B => joinSpan_eq_top hθ hweight hfill A B) P Q)

include hθ hweight hfill in
/-- If the spaces of connected surfaces are finite-dimensional, so are all spaces. -/
theorem finite_of_forall_connected
    (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V)
    (hc : ∀ S : ExtendedSurface, ConnectedSpace S.surface.carrier →
      Module.Finite ℂ (bhmvSpace θ S)) (S : ExtendedSurface) :
    Module.Finite ℂ (bhmvSpace θ S) := by
  suffices h : ∀ X : ClosedOrientedManifold 2, ∀ T : ExtendedSurface, T.surface = X →
      Module.Finite ℂ (bhmvSpace θ T) from h _ S rfl
  intro X
  induction X using ClosedOrientedManifold.induction_components with
  | hempty X hX =>
    rintro T rfl
    have : IsEmpty ExtendedSurface.empty.surface.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
    obtain ⟨j, hj⟩ := exists_diffeomorph_of_isEmpty ExtendedSurface.empty T
    refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ _
      (vector θ (cylinder j hj))) fun v => ?_
    induction v using induction_vector with
    | h x =>
      obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_isEmpty hθ hmul j hj x
      exact ⟨c, hc.symm⟩
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩ := And.intro ha hb
      exact ⟨r + s, map_add _ r s⟩
    | smul c a ha =>
      obtain ⟨r, rfl⟩ := ha
      exact ⟨c • r, map_smul _ c r⟩
  | hunion X Y Z hY ihZ e he =>
    rintro T rfl
    have := Y.finiteDimensional_realFirstCohomology
    have := Z.finiteDimensional_realFirstCohomology
    obtain ⟨lY, hlY⟩ := exists_isLagrangian Y.cupForm_isAlt
    obtain ⟨lZ, hlZ⟩ := exists_isLagrangian Z.cupForm_isAlt
    let P : ExtendedSurface := ⟨Y, lY, hlY⟩
    let Q : ExtendedSurface := ⟨Z, lZ, hlZ⟩
    have := hc P hY
    have := ihZ Q rfl
    have := finite_disjointUnion hθ hweight hfill (P := P) (Q := Q)
    refine Module.Finite.of_surjective (map hθ (cylinder (S := P.disjointUnion Q) e he))
      (LinearMap.range_eq_top.1 (eq_top_iff.2 fun v _ => induction_vector v (fun x => ?_)
        (zero_mem _) (fun _ _ => add_mem) fun c _ => Submodule.smul_mem _ c))
    exact LinearMap.map_le_range (vector_mem_splitSpan hθ hweight hfill
      (P := P) (Q := Q) (e := e) (he := he) x)

end bhmvSpace

end Canon

end
