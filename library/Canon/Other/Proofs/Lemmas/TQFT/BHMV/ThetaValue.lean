import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationTransport
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# Values of `θ_p` on parts

Values multiply when closed linked bordisms are put side by side, and they are unique as soon as
the invariants of connected manifolds are invariant and unique: the decomposition in the
definition is the one into connected components.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace LinkedBordism

variable {p : ℕ} {a : ℂˣ} {x y : ℂ}
  {U W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty}

/-- Glued along a surface without points, the weights add. -/
theorem weight_comp_of_isEmpty {S T R : ExtendedSurface} [IsEmpty T.surface.carrier]
    (M : LinkedBordism S T) (N : LinkedBordism T R) :
    (M.comp N).weight = M.weight + N.weight := by
  show M.weight + N.weight - maslovIndex T.surface.cupForm
    (M.bordism.pushLagrangian S.lagrangian) T.lagrangian
    (N.bordism.pullLagrangian R.lagrangian) = M.weight + N.weight
  rw [Subsingleton.elim (M.bordism.pushLagrangian S.lagrangian) T.lagrangian,
    maslovIndex_self T.surface.cupForm_isAlt, sub_zero]

/-- More weight multiplies a value of `θ_p` by a power of `κ`. -/
theorem IsThetaValue.add_weight
    (hκ : LinkDiagram.bhmvKappa p a ≠ 0) (h : W.IsThetaValue p a x) (k : ℤ) :
    ({ W with weight := W.weight + k } :
        LinkedBordism ExtendedSurface.empty ExtendedSurface.empty).IsThetaValue p a
      (LinkDiagram.bhmvKappa p a ^ k * x) := by
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, rfl⟩ := h
  refine ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, ?_⟩
  show _ = LinkDiagram.bhmvKappa p a ^ (W.weight + k) * _
  rw [zpow_add₀ hκ]
  ring

/-- A closed linked bordism cut into two open parts has the product of their values. -/
theorem IsThetaValue.mul_of_parts (hκ : LinkDiagram.bhmvKappa p a ≠ 0)
    {i : W.bordism.carrier → U.bordism.carrier} {j : V.bordism.carrier → U.bordism.carrier}
    (hi : Injective i) (hj : Injective j) (hij : Disjoint (range i) (range j))
    (hu : range i ∪ range j = univ)
    (hid : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ i)
    (hjd : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ j)
    (hio : IsOrientationPreserving W.bordism.orientation U.bordism.orientation i)
    (hjo : IsOrientationPreserving V.bordism.orientation U.bordism.orientation j)
    (hw : U.weight = W.weight + V.weight)
    (hs : tangentMap (collarModel 2) (collarModel 2) i '' W.link.support ∪
      tangentMap (collarModel 2) (collarModel 2) j '' V.link.support = U.link.support)
    (hx : W.IsThetaValue p a x) (hy : V.IsThetaValue p a y) : U.IsThetaValue p a (x * y) := by
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, rfl⟩ := hx
  obtain ⟨m, N, g, K, w, hg, hgd, hgu, hgs, hw', rfl⟩ := hy
  let C : Fin (n + m) → ClosedOrientedManifold 3 := Fin.append M N
  let P : ∀ k : Fin n ⊕ Fin m, (Sum.elim M N k).carrier → U.bordism.carrier :=
    Sum.rec (fun k => i ∘ f k) fun k => j ∘ g k
  let Q : ∀ k : Fin n ⊕ Fin m, FramedLink (𝓡 3) (Sum.elim M N k).carrier :=
    Sum.rec (fun k => L k) fun k => K k
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨n + m, fun k => Sum.elim M N (e k), fun k => P (e k), fun k => Q (e k),
    fun k => Sum.elim v w (e k), fun k => ?_, fun k l hkl => ?_, ?_, ?_, fun k => ?_, ?_⟩
  · have h : ∀ k, ConnectedSpace (Sum.elim M N k).carrier ∧ Injective (P k) ∧
        IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (P k) ∧
        IsOrientationPreserving (Sum.elim M N k).orientation U.bordism.orientation (P k) := by
      rintro (k | k)
      · obtain ⟨hc, hinj, hd, ho⟩ := hf k
        exact ⟨hc, hi.comp hinj, fun q => (hd q).comp _ _ (hid _),
          hio.comp ho (hid.mdifferentiable (by simp)) (hd.mdifferentiable (by simp))⟩
      · obtain ⟨hc, hinj, hd, ho⟩ := hg k
        exact ⟨hc, hj.comp hinj, fun q => (hd q).comp _ _ (hjd _),
          hjo.comp ho (hjd.mdifferentiable (by simp)) (hd.mdifferentiable (by simp))⟩
    exact h (e k)
  · have hne : e k ≠ e l := e.injective.ne hkl
    show Disjoint (range (P (e k))) (range (P (e l)))
    generalize e k = k', e l = l' at hne
    rcases k' with k | k <;> rcases l' with l | l
    · rw [show range (P (.inl k)) = i '' range (f k) from range_comp _ _,
        show range (P (.inl l)) = i '' range (f l) from range_comp _ _]
      exact (disjoint_image_iff hi).2 (hfd fun h => hne (congrArg _ h))
    · exact hij.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
    · exact (hij.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)).symm
    · rw [show range (P (.inr k)) = j '' range (g k) from range_comp _ _,
        show range (P (.inr l)) = j '' range (g l) from range_comp _ _]
      exact (disjoint_image_iff hj).2 (hgd fun h => hne (congrArg _ h))
  · rw [e.surjective.iUnion_comp (fun k => range (P k)), iUnion_sum, ← hu, ← image_univ (f := i),
      ← image_univ (f := j), ← hfu, ← hgu, image_iUnion, image_iUnion]
    exact congrArg₂ _ (iUnion_congr fun _ => range_comp _ _) (iUnion_congr fun _ => range_comp _ _)
  · rw [e.surjective.iUnion_comp
        (fun k => tangentMap (𝓡 3) (collarModel 2) (P k) '' (Q k).support), iUnion_sum,
      ← hs, ← hfs, ← hgs, image_iUnion, image_iUnion]
    refine congrArg₂ _ (iUnion_congr fun k => ?_) (iUnion_congr fun k => ?_)
    · rw [image_image]
      exact image_congr fun q _ => tangentMap_comp_at q
        (hid.mdifferentiable (by simp) _) ((hf k).2.2.1.mdifferentiable (by simp) _)
    · rw [image_image]
      exact image_congr fun q _ => tangentMap_comp_at q
        (hjd.mdifferentiable (by simp) _) ((hg k).2.2.1.mdifferentiable (by simp) _)
  · exact Sum.rec (motive := fun k => (Sum.elim M N k).IsPairValue p a (Q k) (Sum.elim v w k))
      hv hw' (e k)
  · rw [e.prod_comp, Fintype.prod_sum_type, hw, zpow_add₀ hκ]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

/-- Gluing closed linked bordisms along the empty surface multiplies the values of `θ_p`. -/
theorem IsThetaValue.comp (hκ : LinkDiagram.bhmvKappa p a ≠ 0) (hx : W.IsThetaValue p a x)
    (hy : V.IsThetaValue p a y) :
    (W.comp V).IsThetaValue p a (x * y) := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  let G := W.bordism.gluing V.bordism
  have h₁ : ∀ q, q ∈ G.away₁ := fun q ⟨s, _⟩ => isEmptyElim s
  have h₂ : ∀ q, q ∈ G.away₂ := fun q ⟨s, _⟩ => isEmptyElim s
  have c₁ := W.bordism.isOrientationPreserving_gluing₁ V.bordism
  have c₂ := W.bordism.isOrientationReversing_gluing₂ V.bordism
  refine hx.mul_of_parts hκ G.inl_injective G.inr_injective ?_ ?_
    (fun q => G.isLocalDiffeomorphAt_inl (h₁ q)) (fun q => G.isLocalDiffeomorphAt_inr (h₂ q))
    (fun q => G.preservesOrientationAt_inl (hc₁ := c₁) (hc₂ := c₂) (h₁ q))
    (fun q => G.preservesOrientationAt_inr (hc₁ := c₁) (hc₂ := c₂) (h₂ q))
    (weight_comp_of_isEmpty W V) ?_ hy
  · exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨r, hr⟩ => G.inl_ne_inr (h₁ q) (hq.trans hr.symm)
  · exact eq_univ_of_forall fun z => (G.exists_inl_or_inr z).elim
      (fun ⟨q, hq⟩ => .inl ⟨q, hq⟩) fun ⟨q, hq⟩ => .inr ⟨q, hq⟩
  · exact (support_comp W V).symm

/-- The closed bordism obtained from two closed ones side by side by joining the two copies of the
empty surface has the product of their values. -/
theorem IsThetaValue.join (hκ : LinkDiagram.bhmvKappa p a ≠ 0)
    (hs : IsOrientationPreserving
      (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.orientation
      ExtendedSurface.empty.surface.orientation emptyDouble.symm)
    (hx : W.IsThetaValue p a x) (hy : V.IsThetaValue p a y) :
    ((W.join V).comp (cylinder emptyDouble.symm hs)).IsThetaValue p a (x * y) := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have : IsEmpty (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.carrier :=
    emptyDouble.symm.toEquiv.isEmpty
  let G := (cylinder emptyDouble fun z => isEmptyElim z).bordism.gluing (W.sum V).bordism
  let G' := (W.join V).bordism.gluing (cylinder emptyDouble.symm hs).bordism
  have hG : ∀ q, q ∈ G.away₂ := fun q ⟨s, _⟩ => isEmptyElim s
  have hG' : ∀ q, q ∈ G'.away₁ := fun q ⟨s, _⟩ => isEmptyElim s
  have hd : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (G'.inl ∘ G.inr) :=
    fun q => (G.isLocalDiffeomorphAt_inr (hG q)).comp _ _ (G'.isLocalDiffeomorphAt_inl (hG' _))
  have c₁ := (cylinder emptyDouble fun z => isEmptyElim z).bordism.isOrientationPreserving_gluing₁
    (W.sum V).bordism
  have c₂ := (cylinder emptyDouble fun z => isEmptyElim z).bordism.isOrientationReversing_gluing₂
    (W.sum V).bordism
  have d₁ := (W.join V).bordism.isOrientationPreserving_gluing₁
    (cylinder emptyDouble.symm hs).bordism
  have d₂ := (W.join V).bordism.isOrientationReversing_gluing₂
    (cylinder emptyDouble.symm hs).bordism
  have ho : IsOrientationPreserving (W.sum V).bordism.orientation
      ((W.join V).comp (cylinder emptyDouble.symm hs)).bordism.orientation (G'.inl ∘ G.inr) :=
    fun q => (G'.preservesOrientationAt_inl (hc₁ := d₁) (hc₂ := d₂) (hG' _)).comp
      (G.preservesOrientationAt_inr (hc₁ := c₁) (hc₂ := c₂) (hG q))
      ((G'.isLocalDiffeomorphAt_inl (hG' _)).mdifferentiableAt (by simp))
      ((G.isLocalDiffeomorphAt_inr (hG q)).mdifferentiableAt (by simp))
  have hl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞
      (Sum.inl : W.bordism.carrier → W.bordism.carrier ⊕ V.bordism.carrier) :=
    isLocalDiffeomorph_inl
  have hr : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞
      (Sum.inr : V.bordism.carrier → W.bordism.carrier ⊕ V.bordism.carrier) :=
    isLocalDiffeomorph_inr
  refine hx.mul_of_parts hκ (i := (G'.inl ∘ G.inr) ∘ Sum.inl) (j := (G'.inl ∘ G.inr) ∘ Sum.inr)
    ((G'.inl_injective.comp G.inr_injective).comp Sum.inl_injective)
    ((G'.inl_injective.comp G.inr_injective).comp Sum.inr_injective) ?_ ?_
    (fun q => (hl q).comp _ _ (hd _)) (fun q => (hr q).comp _ _ (hd _))
    (ho.comp (W.bordism.orientation.isOrientationPreserving_inl V.bordism.orientation)
      (hd.mdifferentiable (by simp)) mdifferentiableAt_inl)
    (ho.comp (W.bordism.orientation.isOrientationPreserving_inr V.bordism.orientation)
      (hd.mdifferentiable (by simp)) mdifferentiableAt_inr) ?_ ?_ hy
  · exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨r, hr⟩ =>
      Sum.inr_ne_inl ((G'.inl_injective.comp G.inr_injective) (hr.trans hq.symm))
  · refine eq_univ_of_forall fun z => ?_
    rcases G'.exists_inl_or_inr z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rcases G.exists_inl_or_inr u with ⟨w, rfl⟩ | ⟨w | w, rfl⟩
      · exact isEmptyElim w.1
      · exact .inl ⟨w, rfl⟩
      · exact .inr ⟨w, rfl⟩
    · exact isEmptyElim u.1
  · rw [weight_comp_of_isEmpty]
    show (W.join V).weight + 0 = _
    rw [add_zero]
    show ((cylinder emptyDouble fun z => isEmptyElim z).comp (W.sum V)).weight = _
    rw [weight_comp_of_isEmpty]
    show 0 + (W.weight + V.weight) = _
    rw [zero_add]
  · have h : ((W.join V).comp (cylinder emptyDouble.symm hs)).link.support =
        tangentMap (collarModel 2) (collarModel 2) G'.inl ''
          (tangentMap (collarModel 2) (collarModel 2) G.inr ''
            (W.sum V).link.support) := by
      have hc : ∀ {S T : ExtendedSurface} (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
          (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ),
          (cylinder φ hφ).link.support = ∅ := fun _ _ => eq_empty_of_forall_notMem fun _ h =>
          (mem_iUnion.1 h).choose.elim0
      have h₁ : (W.join V).link.support =
          tangentMap (collarModel 2) (collarModel 2) G.inr '' (W.sum V).link.support := by
        refine (support_comp (cylinder emptyDouble fun z => isEmptyElim z) (W.sum V)).trans ?_
        erw [hc _ _, image_empty]
        exact empty_union _
      refine (support_comp (W.join V) (cylinder emptyDouble.symm hs)).trans ?_
      erw [h₁, hc _ _, image_empty]
      exact union_empty _
    have h' := support_sum W V
    refine Eq.trans ?_ (h.trans ((congrArg _ ((congrArg _ h').trans (image_union _ _ _))).trans
      (image_union _ _ _))).symm
    have hinr : MDifferentiable (collarModel 2) (collarModel 2) G.inr := fun q =>
      (G.isLocalDiffeomorphAt_inr (hG q)).mdifferentiableAt (by simp)
    have hinl : MDifferentiable (collarModel 2) (collarModel 2) G'.inl := fun q =>
      (G'.isLocalDiffeomorphAt_inl (hG' q)).mdifferentiableAt (by simp)
    refine congrArg₂ _
      (((image_congr fun q _ => ?_).trans (image_comp _ _ _)).trans (congrArg _ (image_comp _ _ _)))
      (((image_congr fun q _ => ?_).trans (image_comp _ _ _)).trans (congrArg _ (image_comp _ _ _)))
    · show _ = tangentMap (collarModel 2) (collarModel 2) G'.inl
        (tangentMap (collarModel 2) (collarModel 2) G.inr _)
      exact (tangentMap_comp_at q (hd.mdifferentiable (by simp) _)
        (hl.mdifferentiable (by simp) _)).trans (tangentMap_comp_at _ (hinl _) (hinr _))
    · exact (tangentMap_comp_at q (hd.mdifferentiable (by simp) _)
        (hr.mdifferentiable (by simp) _)).trans (tangentMap_comp_at _ (hinl _) (hinr _))

/-- The embedded parts of the link lie each over the range of its embedding. -/
theorem image_support_eq {n : ℕ} {M : Fin n → ClosedOrientedManifold 3}
    {f : ∀ l, (M l).carrier → W.bordism.carrier} {L : ∀ l, FramedLink (𝓡 3) (M l).carrier}
    (hd : Pairwise (onFun Disjoint fun l => range (f l)))
    (hs : (⋃ l, tangentMap (𝓡 3) (collarModel 2) (f l) '' (L l).support) = W.link.support)
    (l : Fin n) : tangentMap (𝓡 3) (collarModel 2) (f l) '' (L l).support =
      W.link.support ∩ Bundle.TotalSpace.proj ⁻¹' range (f l) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hs ▸ mem_iUnion.2 ⟨l, q, hq, rfl⟩, q.proj, rfl⟩
  · rintro u ⟨hu, hul⟩
    rw [← hs] at hu
    obtain ⟨l', q, hq, rfl⟩ := mem_iUnion.1 hu
    by_cases hl : l' = l
    · subst hl
      exact ⟨q, hq, rfl⟩
    · exact absurd hul (disjoint_left.1 (hd hl) ⟨q.proj, rfl⟩)

/-- Two orientation preserving embeddings with the same range differ by an orientation preserving
diffeomorphism. -/
theorem exists_diffeomorph_of_range_eq {A B : ClosedOrientedManifold 3} [Nonempty A.carrier]
    [Nonempty B.carrier] {f : A.carrier → W.bordism.carrier} {g : B.carrier → W.bordism.carrier}
    (hif : Injective f) (hdf : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ f)
    (hof : IsOrientationPreserving A.orientation W.bordism.orientation f)
    (hig : Injective g) (hdg : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ g)
    (hog : IsOrientationPreserving B.orientation W.bordism.orientation g)
    (hfg : range f = range g) :
    ∃ φ : A.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ B.carrier,
      IsOrientationPreserving A.orientation B.orientation φ ∧
        ∀ q, tangentMap (𝓡 3) (collarModel 2) f q =
          tangentMap (𝓡 3) (collarModel 2) g (tangentMap (𝓡 3) (𝓡 3) φ q) := by
  let Φ := hdf.toPartialDiffeomorphOfInjective hif
  let Ψ := hdg.toPartialDiffeomorphOfInjective hig
  have hmem : ∀ z, f z ∈ range g := fun z => hfg.le (mem_range_self z)
  have hmem' : ∀ q, g q ∈ range f := fun q => hfg.ge (mem_range_self q)
  let φ : A.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ B.carrier :=
    { toFun := fun z => Ψ.invFun (f z)
      invFun := fun q => Φ.invFun (g q)
      left_inv := fun z => hif ((invFun_eq (hmem' _)).trans (invFun_eq (hmem z)))
      right_inv := fun q => hig ((invFun_eq (hmem _)).trans (invFun_eq (hmem' q)))
      contMDiff_toFun := Ψ.contMDiffOn_invFun.comp_contMDiff hdf.contMDiff hmem
      contMDiff_invFun := Φ.contMDiffOn_invFun.comp_contMDiff hdg.contMDiff hmem' }
  have hgφ : g ∘ φ = f := funext fun z => invFun_eq (hmem z)
  have hgd : MDifferentiable (𝓡 3) (collarModel 2) g := hdg.mdifferentiable (by simp)
  have hφd : MDifferentiable (𝓡 3) (𝓡 3) φ := φ.mdifferentiable (by simp)
  refine ⟨φ, fun z => PreservesOrientationAt.of_comp_left (hog (φ z)) (hgφ.symm ▸ hof z) (hgd _)
    (hφd z), fun q => ?_⟩
  rw [← tangentMap_comp_at q (hgd _) (hφd _), hgφ]

/-- Two embeddings of manifolds with the same range and the same link give the same invariants of
pairs. -/
theorem isPairValue_of_range_eq {A B : ClosedOrientedManifold 3} [Nonempty A.carrier]
    [Nonempty B.carrier] {f : A.carrier → W.bordism.carrier} {g : B.carrier → W.bordism.carrier}
    (hif : Injective f) (hdf : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ f)
    (hof : IsOrientationPreserving A.orientation W.bordism.orientation f)
    (hig : Injective g) (hdg : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ g)
    (hog : IsOrientationPreserving B.orientation W.bordism.orientation g)
    (hfg : range f = range g) {L : FramedLink (𝓡 3) A.carrier} {K : FramedLink (𝓡 3) B.carrier}
    (hs : tangentMap (𝓡 3) (collarModel 2) f '' L.support =
      tangentMap (𝓡 3) (collarModel 2) g '' K.support)
    (h : A.IsPairValue p a L x) : B.IsPairValue p a K x := by
  obtain ⟨φ, hφo, hcomp⟩ := exists_diffeomorph_of_range_eq hif hdf hof hig hdg hog hfg
  refine h.of_diffeomorph (φ := φ) hφo ?_
  have hinj : Injective (tangentMap (𝓡 3) (collarModel 2) g) := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ e
    obtain rfl : z = z' := hig (congrArg Bundle.TotalSpace.proj e)
    exact congrArg _ ((bijective_differential (hdg z) (by simp)).injective
      (eq_of_heq (Bundle.TotalSpace.mk.inj e).2))
  refine (image_eq_image hinj).1 ?_
  rw [image_image, image_congr fun q _ => (hcomp q).symm, hs]

/-- A value of `θ_p` is computed on any decomposition of the bordism into connected parts, from
the links that these parts carry. -/
theorem IsThetaValue.exists_links {n : ℕ} {M : Fin n → ClosedOrientedManifold 3}
    {f : ∀ i, (M i).carrier → W.bordism.carrier}
    (hf : ∀ i, ConnectedSpace (M i).carrier ∧ Injective (f i) ∧
      IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (f i) ∧
      IsOrientationPreserving (M i).orientation W.bordism.orientation (f i))
    (hfd : Pairwise (onFun Disjoint fun i => range (f i))) (hfu : (⋃ i, range (f i)) = univ)
    (hx : W.IsThetaValue p a x) :
    ∃ (K : ∀ i, FramedLink (𝓡 3) (M i).carrier) (v : Fin n → ℂ),
      (∀ i, (K i).support = tangentMap (𝓡 3) (collarModel 2) (f i) ⁻¹' W.link.support) ∧
      (∀ i, (M i).IsPairValue p a (K i) (v i)) ∧
      x = LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, v i := by
  obtain ⟨m, N, g, L, w, hg, hgd, hgu, hgs, hw, rfl⟩ := hx
  have clopen : ∀ {k : ℕ} (N : Fin k → ClosedOrientedManifold 3)
      (g : ∀ l, (N l).carrier → W.bordism.carrier),
      (∀ l, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (g l)) → ∀ l, IsClopen (range (g l)) :=
    fun N g hd l => ⟨(isCompact_range (hd l).contMDiff.continuous).isClosed, (hd l).isOpen_range⟩
  have meet : ∀ k, ∃ l, range (f k) = range (g l) := fun k => by
    have := (hf k).1
    obtain ⟨z⟩ : Nonempty (M k).carrier := inferInstance
    obtain ⟨l, q, hq⟩ := mem_iUnion.1 (hgu.ge (mem_univ (f k z)))
    have := (hg l).1
    exact ⟨l, Subset.antisymm
      ((isPreconnected_range (hf k).2.2.1.contMDiff.continuous).subset_isClopen
        (clopen N g (fun l => (hg l).2.2.1) l) ⟨f k z, mem_range_self z, q, hq⟩)
      ((isPreconnected_range (hg l).2.2.1.contMDiff.continuous).subset_isClopen
        (clopen M f (fun k => (hf k).2.2.1) k) ⟨g l q, mem_range_self q, z, hq.symm⟩)⟩
  choose σ hσ using meet
  have hbij : Bijective σ := by
    refine ⟨fun k k' hk => ?_, fun l => ?_⟩
    · by_contra hne
      have := (hf k).1
      have hd := hfd hne
      rw [onFun, hσ k, hσ k', ← hk] at hd
      exact (range_nonempty (f k)).ne_empty ((hσ k).trans (disjoint_self.1 hd))
    · have := (hg l).1
      obtain ⟨q⟩ : Nonempty (N l).carrier := inferInstance
      obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hfu.ge (mem_univ (g l q)))
      refine ⟨k, ?_⟩
      by_contra hne
      have hd : Disjoint (range (g (σ k))) (range (g l)) := hgd hne
      exact disjoint_left.1 hd ((hσ k).le ⟨z, hz⟩) ⟨q, rfl⟩
  have hK : ∀ k, ∃ K : FramedLink (𝓡 3) (M k).carrier,
      K.support = tangentMap (𝓡 3) (collarModel 2) (f k) ⁻¹' W.link.support ∧
        (M k).IsPairValue p a K (w (σ k)) := fun k => by
    obtain ⟨hcf, hif, hdf, hof⟩ := hf k
    obtain ⟨hcg, hig, hdg, hog⟩ := hg (σ k)
    obtain ⟨φ, -, hcomp⟩ := exists_diffeomorph_of_range_eq hig hdg hog hif hdf hof (hσ k).symm
    let K := (L (σ k)).mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _
    have hs : tangentMap (𝓡 3) (collarModel 2) (g (σ k)) '' (L (σ k)).support =
        tangentMap (𝓡 3) (collarModel 2) (f k) '' K.support := by
      rw [FramedLink.support_mapAt, image_image, image_congr fun q _ => hcomp q]
      rfl
    refine ⟨K, ?_, isPairValue_of_range_eq hig hdg hog hif hdf hof (hσ k).symm hs (hw _)⟩
    have hinj : Injective (tangentMap (𝓡 3) (collarModel 2) (f k)) := by
      rintro ⟨z, u⟩ ⟨z', u'⟩ e
      obtain rfl : z = z' := hif (congrArg Bundle.TotalSpace.proj e)
      exact congrArg _ ((bijective_differential (hdf z) (by simp)).injective
        (eq_of_heq (Bundle.TotalSpace.mk.inj e).2))
    rw [← preimage_image_eq K.support hinj, ← hs, image_support_eq hgd hgs (σ k), preimage_inter,
      ← hσ k]
    exact inter_eq_left.2 fun q _ => ⟨q.proj, rfl⟩
  choose K hKs hKv using hK
  exact ⟨K, fun k => w (σ k), hKs, hKv,
    congrArg _ (Fintype.prod_bijective σ hbij _ _ fun _ => rfl).symm⟩

/-- If each connected manifold containing a link has at most one invariant, then `θ_p` has at most
one value: the decomposition in the definition is forced. -/
theorem IsThetaValue.unique
    (h : ∀ (A : ClosedOrientedManifold 3), ConnectedSpace A.carrier →
      ∀ (L : FramedLink (𝓡 3) A.carrier) (s t : ℂ),
        A.IsPairValue p a L s → A.IsPairValue p a L t → s = t)
    (hx : W.IsThetaValue p a x) (hy : W.IsThetaValue p a y) : x = y := by
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, rfl⟩ := hx
  obtain ⟨K, w, hKs, hKw, rfl⟩ := hy.exists_links hf hfd hfu
  refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
  obtain ⟨hc, hif, hdf, hof⟩ := hf k
  refine h _ hc (K k) _ _ (isPairValue_of_range_eq hif hdf hof hif hdf hof rfl ?_ (hv k)) (hKw k)
  rw [image_support_eq hfd hfs k, hKs k, image_preimage_eq_inter_range]
  refine congrArg _ (Subset.antisymm (fun q hq => ?_) ?_)
  · obtain ⟨z, hz⟩ := hq
    obtain ⟨u, hu⟩ := (bijective_differential (hdf z) (by simp)).surjective
      (hz.symm ▸ q.2 : TangentSpace (collarModel 2) (f k z))
    obtain ⟨q₀, q₁⟩ := q
    obtain rfl : f k z = q₀ := hz
    exact ⟨⟨z, u⟩, congrArg (Bundle.TotalSpace.mk _) hu⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨q.proj, rfl⟩

/-- On a connected closed bordism the values of `θ_p` are the invariants of the pair it carries,
times the power of `κ` that its weight gives. -/
theorem isThetaValue_iff_of_diffeomorph {X : ClosedOrientedManifold 3} [ConnectedSpace X.carrier]
    {φ : X.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.bordism.carrier}
    (hφ : IsOrientationPreserving X.orientation W.bordism.orientation φ)
    {L : FramedLink (𝓡 3) X.carrier}
    (hL : W.link.support = tangentMap (𝓡 3) (collarModel 2) φ '' L.support) :
    W.IsThetaValue p a x ↔
      ∃ v, X.IsPairValue p a L v ∧ x = LinkDiagram.bhmvKappa p a ^ W.weight * v := by
  constructor
  · rintro ⟨n, M, f, K, v, hf, hfd, hfu, hfs, hv, rfl⟩
    have : ConnectedSpace W.bordism.carrier :=
      φ.surjective.connectedSpace φ.contMDiff.continuous
    have hrange : ∀ k, range (f k) = univ := fun k => by
      have := (hf k).1
      exact IsClopen.eq_univ ⟨(isCompact_range (hf k).2.2.1.contMDiff.continuous).isClosed,
        (hf k).2.2.1.isOpen_range⟩ (range_nonempty _)
    obtain ⟨k₀, -, -⟩ := mem_iUnion.1 (hfu.ge (mem_univ (Classical.arbitrary W.bordism.carrier)))
    have hk : ∀ k, k = k₀ := fun k => by
      by_contra hne
      have hd : Disjoint (range (f k)) (range (f k₀)) := hfd hne
      rw [hrange k, hrange k₀] at hd
      exact univ_nonempty.ne_empty (disjoint_self.1 hd)
    obtain ⟨hc, hi, hd, ho⟩ := hf k₀
    refine ⟨v k₀, isPairValue_of_range_eq hi hd ho φ.injective φ.isLocalDiffeomorph hφ
      ((hrange k₀).trans φ.surjective.range_eq.symm) ?_ (hv k₀), ?_⟩
    · rw [image_support_eq hfd hfs k₀, hrange k₀, preimage_univ, inter_univ]
      exact hL
    · rw [Fintype.prod_eq_single k₀ fun k hne => absurd (hk k) hne]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨1, fun _ => X, fun _ => φ, fun _ => L, fun _ => v,
      fun _ => ⟨inferInstance, φ.injective, φ.isLocalDiffeomorph, hφ⟩, Subsingleton.pairwise,
      ?_, ?_, fun _ => hv, by simp⟩
    · rw [iUnion_const]
      exact φ.surjective.range_eq
    · exact (iUnion_const _).trans hL.symm

end LinkedBordism

end Canon

end
