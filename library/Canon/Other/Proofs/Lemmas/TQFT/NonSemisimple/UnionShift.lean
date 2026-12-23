import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PathPairing

/-!
# Degree shifts of disjoint unions

A disjoint union stays one when both parts and the whole are shifted by degrees that agree on
each part, so the degree cylinder of a disjoint union is the union of those of the parts. Every
disjoint union of two products shifted by degrees is the product shifted by their juxtaposition.

## Main results

* `Canon.DecoratedCobordism.IsDisjointUnion.degreeShift`;
* `Canon.DecoratedSurface.isDisjointUnion_degreeCylinder`;
* `Canon.DecoratedCobordism.IsDisjointUnion.isShiftedProduct`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- A disjoint union stays one when the parts are shifted by degrees and the whole by their
juxtaposition. -/
theorem DecoratedCobordism.IsDisjointUnion.degreeShift {S T S' T' : DecoratedSurface r}
    {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {K : DecoratedCobordism (S.disjointUnion S') (T.disjointUnion T')}
    (h : IsDisjointUnion M N K) (ϕ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (ψ : Fin T'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsDisjointUnion (M.degreeShift ϕ) (N.degreeShift ψ) (K.degreeShift (Fin.append ϕ ψ)) := by
  obtain ⟨hw, φ, hφ, hin, hout, himg, hcp, hst, ⟨j, hj, hjv, hjω⟩, k, hk, hkv, hkω⟩ := h
  refine ⟨hw, φ, hφ, hin, hout, himg, hcp, hst, ⟨j, hj, hjv, ?_⟩, k, hk, hkv, ?_⟩
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hjω
      (RelativeCohomologyOne.map_connecting_eq j hj _ _ fun p hp ↦ ?_))
    show K.topDegree (Fin.append ϕ ψ) (j p).1 = M.topDegree ϕ p.1
    rcases hp with ⟨x, -, hx⟩ | ⟨y, ⟨i, rfl⟩, hy⟩
    · rw [show (j p).1 = K.bordism.inFace (Sum.inl x) from φ.injective ((hjv p).trans
        ((congrArg Sum.inl hx.symm).trans (hin (Sum.inl x)).symm)), ← hx, M.topDegree_inFace]
      exact K.topDegree_inFace _ _
    · rw [show (j p).1 = K.bordism.outFace (Sum.inl (T.basePoint i)) from φ.injective
        ((hjv p).trans ((congrArg Sum.inl hy.symm).trans (hout (Sum.inl (T.basePoint i))).symm)),
          ← hy,
        M.topDegree_outFace, T.componentDegree_basePoint]
      refine (K.topDegree_outFace _ _).trans ?_
      rw [show Sum.inl (T.basePoint i) = (T.disjointUnion T').basePoint
            (Fin.castAdd T'.numComponents i) from
          (congrArg (Sum.map T.basePoint T'.basePoint) (finSumFinEquiv_symm_apply_castAdd i)).symm]
      exact ((T.disjointUnion T').componentDegree_basePoint _ _).trans (Fin.append_left ϕ ψ i)
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hkω
      (RelativeCohomologyOne.map_connecting_eq k hk _ _ fun p hp ↦ ?_))
    show K.topDegree (Fin.append ϕ ψ) (k p).1 = N.topDegree ψ p.1
    rcases hp with ⟨x, -, hx⟩ | ⟨y, ⟨i, rfl⟩, hy⟩
    · rw [show (k p).1 = K.bordism.inFace (Sum.inr x) from φ.injective ((hkv p).trans
        ((congrArg Sum.inr hx.symm).trans (hin (Sum.inr x)).symm)), ← hx, N.topDegree_inFace]
      exact K.topDegree_inFace _ _
    · rw [show (k p).1 = K.bordism.outFace (Sum.inr (T'.basePoint i)) from φ.injective
        ((hkv p).trans ((congrArg Sum.inr hy.symm).trans (hout (Sum.inr (T'.basePoint i))).symm)),
        ← hy, N.topDegree_outFace, T'.componentDegree_basePoint]
      refine (K.topDegree_outFace _ _).trans ?_
      rw [show Sum.inr (T'.basePoint i) = (T.disjointUnion T').basePoint
            (Fin.natAdd T.numComponents i) from
          (congrArg (Sum.map T.basePoint T'.basePoint) (finSumFinEquiv_symm_apply_natAdd i)).symm]
      exact ((T.disjointUnion T').componentDegree_basePoint _ _).trans (Fin.append_right ϕ ψ i)

/-- The degree cylinder of a disjoint union is the disjoint union of those of the parts. -/
theorem DecoratedSurface.isDisjointUnion_degreeCylinder (S T : DecoratedSurface r)
    (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (ψ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    DecoratedCobordism.IsDisjointUnion (S.degreeCylinder ϕ) (T.degreeCylinder ψ)
      ((S.disjointUnion T).degreeCylinder (Fin.append ϕ ψ)) :=
  (S.isDisjointUnion_identityCylinder T).degreeShift ϕ ψ

namespace RelativeCohomologyOne

/-- Two classes on a space split into two parts are equal once they are equal on both. -/
lemma eq_of_restrict_parts {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Type} [AddCommGroup A] {s : Set X} {t : Set Y} {u : Set Z}
    (f : C(X, Z)) (hf : MapsTo f s u) (g : C(Y, Z)) (hg : MapsTo g t u) (q : C(Z, X ⊕ Y))
    (hq : MapsTo q u (Sum.elim (· ∈ s) (· ∈ t))) (e : ∀ z, Sum.elim f g (q z) = z)
    {c c' : RelativeCohomologyOne Z A u} (h₁ : map f hf c = map f hf c')
    (h₂ : map g hg c = map g hg c') : c = c' := by
  suffices key : ∀ c : RelativeCohomologyOne Z A u,
      c = map q hq (sum (map f hf c) (map g hg c)) by
    rw [key c, key c', h₁, h₂]
  intro c
  obtain ⟨a, rfl⟩ := mk_surjective c
  refine congrArg mk (Subtype.ext (funext fun σ ↦ ?_))
  show a.1 σ = sumCochain 1 (cochainPullback f 1 a.1) (cochainPullback g 1 a.1) (q.comp σ)
  rcases exists_comp_eq (q.comp σ) with ⟨τ, hτ⟩ | ⟨τ, hτ⟩ <;> rw [← hτ]
  · rw [sumCochain_inl]
    refine congrArg a.1 (ContinuousMap.ext fun x ↦ (e (σ x)).symm.trans ?_)
    exact congrArg (Sum.elim f g) (DFunLike.congr_fun hτ x).symm
  · rw [sumCochain_inr]
    refine congrArg a.1 (ContinuousMap.ext fun x ↦ (e (σ x)).symm.trans ?_)
    exact congrArg (Sum.elim f g) (DFunLike.congr_fun hτ x).symm

end RelativeCohomologyOne

namespace DecoratedSurface

variable (S T : DecoratedSurface r)

/-- The first surface off its points inside the union off its points. -/
def puncturedInl : C(S.Punctured, (S.disjointUnion T).Punctured) :=
  ⟨fun x ↦ ⟨Sum.inl x.1, fun h ↦ x.2 ((S.mem_range_sumPoint T).1 h)⟩,
    (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩

/-- The second surface off its points inside the union off its points. -/
def puncturedInr : C(T.Punctured, (S.disjointUnion T).Punctured) :=
  ⟨fun x ↦ ⟨Sum.inr x.1, fun h ↦ x.2 ((S.mem_range_sumPoint T).1 h)⟩,
    (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩

lemma mapsTo_puncturedInl :
    MapsTo (S.puncturedInl T) S.baseSet (S.disjointUnion T).baseSet := by
  rintro x ⟨i, hi⟩
  refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
  exact (congrArg (Sum.map S.basePoint T.basePoint) (finSumFinEquiv.symm_apply_apply _)).trans
    (congrArg Sum.inl hi)

lemma mapsTo_puncturedInr :
    MapsTo (S.puncturedInr T) T.baseSet (S.disjointUnion T).baseSet := by
  rintro x ⟨i, hi⟩
  refine ⟨finSumFinEquiv (Sum.inr i), ?_⟩
  exact (congrArg (Sum.map S.basePoint T.basePoint) (finSumFinEquiv.symm_apply_apply _)).trans
    (congrArg Sum.inr hi)

lemma map_puncturedInl_omega :
    RelativeCohomologyOne.map (S.puncturedInl T) (S.mapsTo_puncturedInl T)
      (S.disjointUnion T).omega = S.omega :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_inl_sum S.omega
    T.omega)

lemma map_puncturedInr_omega :
    RelativeCohomologyOne.map (S.puncturedInr T) (S.mapsTo_puncturedInr T)
      (S.disjointUnion T).omega = T.omega :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_inr_sum S.omega
    T.omega)

end DecoratedSurface

/-- A disjoint union of shifted products is the product shifted by both. -/
theorem DecoratedCobordism.IsDisjointUnion.isShiftedProduct {S T : DecoratedSurface r}
    {M : DecoratedCobordism S S} {N : DecoratedCobordism T T}
    {K : DecoratedCobordism (S.disjointUnion T) (S.disjointUnion T)}
    {ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {ϕ' : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsDisjointUnion M N K) (hM : M.IsShiftedProduct ϕ) (hN : N.IsShiftedProduct ϕ') :
    K.IsShiftedProduct (Fin.append ϕ ϕ') := by
  obtain ⟨-, φ, -, hin, hout, himg, -, -, ⟨j, hj, hjv, hjω⟩, k, hk, hkv, hkω⟩ := h
  obtain ⟨ψ, hψi, hψo, hψG, π, hπ, g, hπv, hg₀, hg₁, hω⟩ := hM
  obtain ⟨ψ', hψi', hψo', hψG', π', hπ', g', hπv', hg₀', hg₁', hω'⟩ := hN
  let Ψ : K.Carrier ≃ₜ (S.surface.carrier ⊕ T.surface.carrier) × Icc (0 : ℝ) 1 :=
    φ.toHomeomorph.trans ((ψ.sumCongr ψ').trans Homeomorph.sumProdDistrib.symm)
  have hΨi : ∀ x, Ψ (K.bordism.inFace x) = (x, 0) := by
    rintro (x | x)
    · exact (congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' z))
        (hin (Sum.inl x))).trans
          ((congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.inl z)) (hψi x)).trans rfl)
    · exact (congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' z))
        (hin (Sum.inr x))).trans
          ((congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.inr z)) (hψi' x)).trans rfl)
  have hΨo : ∀ x, Ψ (K.bordism.outFace x) = (x, 1) := by
    rintro (x | x)
    · exact (congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' z))
        (hout (Sum.inl x))).trans
          ((congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.inl z)) (hψo x)).trans rfl)
    · exact (congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' z))
        (hout (Sum.inr x))).trans
          ((congrArg (fun z ↦ Homeomorph.sumProdDistrib.symm (Sum.inr z)) (hψo' x)).trans rfl)
  have hmem : ∀ p, (Ψ p).1 ∈ (S.disjointUnion T).points ↔ p ∈ K.graph.image := fun p ↦ by
    refine (S.mem_range_sumPoint T).trans
      (Iff.trans ?_ (Function.Injective.mem_set_image (f := ⇑φ) φ.injective))
    rw [himg]
    show Sum.elim (· ∈ S.points) (· ∈ T.points)
      (Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' (φ p))).1 ↔ _
    rcases φ p with x | x
    · show (ψ x).1 ∈ S.points ↔ _
      exact ⟨fun hx ↦ Or.inl ⟨x, ψ.injective.mem_set_image.1 (hψG.ge hx), rfl⟩,
        fun hx ↦ hx.elim (fun ⟨y, hy, e⟩ ↦ hψG.le ⟨y, hy, congrArg ψ (Sum.inl_injective e)⟩)
          fun ⟨y, _, e⟩ ↦ absurd e Sum.inr_ne_inl⟩
    · show (ψ' x).1 ∈ T.points ↔ _
      exact ⟨fun hx ↦ Or.inr ⟨x, ψ'.injective.mem_set_image.1 (hψG'.ge hx), rfl⟩,
        fun hx ↦ hx.elim (fun ⟨y, _, e⟩ ↦ absurd e Sum.inl_ne_inr)
          fun ⟨y, hy, e⟩ ↦ hψG'.le ⟨y, hy, congrArg ψ' (Sum.inr_injective e)⟩⟩
  let pr : C(K.Complement, (S.disjointUnion T).Punctured) :=
    ⟨fun p ↦ ⟨(Ψ p.1).1, fun hp ↦ p.2 ((hmem _).1 hp)⟩,
      ((continuous_fst.comp Ψ.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have hpr : MapsTo pr (Subtype.val ⁻¹' K.basePoints) (S.disjointUnion T).baseSet := by
    rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · exact (congrArg (fun w ↦ w.1 ∈ range (S.disjointUnion T).basePoint)
        ((congrArg Ψ e.symm).trans (hΨi x))).mpr hx
    · exact (congrArg (fun w ↦ w.1 ∈ range (S.disjointUnion T).basePoint)
        ((congrArg Ψ e.symm).trans (hΨo x))).mpr hx
  let q : C(K.Complement, M.Complement ⊕ N.Complement) := (M.complementSplit N).comp
    ⟨fun p ↦ ⟨φ p.1, fun hp ↦ p.2 (φ.injective.mem_set_image.1
        (himg.symm ▸ (M.graph.image_disjointSum N.graph ▸ hp)))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨Ψ, hΨi, hΨo, Set.ext fun z ↦ ⟨fun ⟨p, hp, e⟩ ↦ e ▸ (hmem p).2 hp,
      fun hz ↦ ⟨Ψ.symm z, (hmem _).1
        ((congrArg (fun w ↦ w.1 ∈ (S.disjointUnion T).points) (Ψ.apply_symm_apply z)).mpr hz),
          Ψ.apply_symm_apply z⟩⟩,
    pr, hpr, K.topFunction (Fin.append ϕ ϕ') K.finite_basePoints, fun _ ↦ rfl,
    fun p i e ↦ (congrArg _ e).trans (K.topDegree_inFace _ _),
    fun p i e ↦ (congrArg _ e).trans ((K.topDegree_outFace _ _).trans
      ((S.disjointUnion T).componentDegree_basePoint _ i)), ?_⟩
  have hq : MapsTo q (Subtype.val ⁻¹' K.basePoints)
      (Sum.elim (· ∈ Subtype.val ⁻¹' M.basePoints) (· ∈ Subtype.val ⁻¹' N.basePoints)) := by
    rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩) <;> refine M.mapsTo_complementSplit N ?_
    · exact Or.inl ⟨x, hx, ((congrArg φ e.symm).trans (hin x)).symm⟩
    · exact Or.inr ⟨x, hx, ((congrArg φ e.symm).trans (hout x)).symm⟩
  refine RelativeCohomologyOne.eq_of_restrict_parts j hj k hk q hq (fun z ↦ ?_) ?_ ?_
  · have e : Sum.map Subtype.val Subtype.val (q z) = φ z.1 := M.map_complementSplit N _
    rcases hz : q z with a | a <;> rw [hz] at e
    exacts [Subtype.ext (φ.injective ((hjv a).trans e)),
      Subtype.ext (φ.injective ((hkv a).trans e))]
  · rw [hjω, hω, map_add, RelativeCohomologyOne.map_map]
    refine congrArg₂ (· + ·) ?_ (RelativeCohomologyOne.map_connecting_eq j hj _ _ fun p hp ↦
      ?_).symm
    · rw [← S.map_puncturedInl_omega T, RelativeCohomologyOne.map_map]
      refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _
      show Sum.inl (π p).1 = (Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' (φ (j p).1))).1
      rw [hjv, hπv]
      rfl
    · show K.topDegree (Fin.append ϕ ϕ') (j p).1 = g ⟨p, hp⟩
      rcases hp with ⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩
      · rw [hg₀ _ i e.symm, show (j p).1 = K.bordism.inFace (Sum.inl (S.basePoint i)) from
          φ.injective ((hjv p).trans ((congrArg Sum.inl e.symm).trans
            (hin (Sum.inl (S.basePoint i))).symm))]
        exact K.topDegree_inFace _ _
      · rw [hg₁ _ i e.symm, show (j p).1 = K.bordism.outFace (Sum.inl (S.basePoint i)) from
          φ.injective ((hjv p).trans ((congrArg Sum.inl e.symm).trans
            (hout (Sum.inl (S.basePoint i))).symm))]
        refine (K.topDegree_outFace _ _).trans ?_
        rw [show Sum.inl (S.basePoint i) = (S.disjointUnion T).basePoint
              (Fin.castAdd T.numComponents i) from
            (congrArg (Sum.map S.basePoint T.basePoint)
              (finSumFinEquiv_symm_apply_castAdd i)).symm]
        exact ((S.disjointUnion T).componentDegree_basePoint _ _).trans (Fin.append_left ϕ ϕ' i)
  · rw [hkω, hω', map_add, RelativeCohomologyOne.map_map]
    refine congrArg₂ (· + ·) ?_ (RelativeCohomologyOne.map_connecting_eq k hk _ _ fun p hp ↦
      ?_).symm
    · rw [← S.map_puncturedInr_omega T, RelativeCohomologyOne.map_map]
      refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _
      show Sum.inr (π' p).1 = (Homeomorph.sumProdDistrib.symm (Sum.map ψ ψ' (φ (k p).1))).1
      rw [hkv, hπv']
      rfl
    · show K.topDegree (Fin.append ϕ ϕ') (k p).1 = g' ⟨p, hp⟩
      rcases hp with ⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩
      · rw [hg₀' _ i e.symm, show (k p).1 = K.bordism.inFace (Sum.inr (T.basePoint i)) from
          φ.injective ((hkv p).trans ((congrArg Sum.inr e.symm).trans
            (hin (Sum.inr (T.basePoint i))).symm))]
        exact K.topDegree_inFace _ _
      · rw [hg₁' _ i e.symm, show (k p).1 = K.bordism.outFace (Sum.inr (T.basePoint i)) from
          φ.injective ((hkv p).trans ((congrArg Sum.inr e.symm).trans
            (hout (Sum.inr (T.basePoint i))).symm))]
        refine (K.topDegree_outFace _ _).trans ?_
        rw [show Sum.inr (T.basePoint i) = (S.disjointUnion T).basePoint
              (Fin.natAdd S.numComponents i) from
            (congrArg (Sum.map S.basePoint T.basePoint)
              (finSumFinEquiv_symm_apply_natAdd i)).symm]
        exact ((S.disjointUnion T).componentDegree_basePoint _ _).trans (Fin.append_right ϕ ϕ' i)

end Canon

end
