import Canon.Other.Proofs.Lemmas.Skein.Height.Reparametrisation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPair
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.BentCylinder
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# The sphere cut along two parallel copies of a surface

A surface in standard position and its translate one unit out along the collar cut the
three-sphere into the handlebodies, a cylinder and the complement. So the bent cylinder glued to
the reverse of the two outer pieces side by side is the three-sphere.

## Main definitions

* `Canon.StandardPair.shiftCollar`: the collar read one unit further out;
* `Canon.StandardPair.cutFilling`: the complement of the translate beside the handlebodies.

## Main results

* `Canon.StandardPair.exists_diffeomorph_cutSphere`
-/

noncomputable section

open Set Function Filter Topology
open Canon.Tie Canon.SphereThree
open scoped Manifold ContDiff

namespace Canon.StandardPair

variable {genera : List ℕ}

section Shift

variable {S : ClosedOrientedManifold 2}
  {c : S.carrier × openUnitInterval → standardHandlebodyUnion genera}

/-- The heights moved one unit up on the line. -/
def shiftHeight : ℝ → ℝ := fun y => Real.sigmoid (y + 1)

theorem shiftHeight_mem (y : ℝ) : shiftHeight y ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- The collar read one unit further out. -/
def shiftCollar (c : S.carrier × openUnitInterval → standardHandlebodyUnion genera) :
    S.carrier × openUnitInterval → standardHandlebodyUnion genera :=
  c ∘ Skein.reparam shiftHeight shiftHeight_mem

theorem contMDiff_shiftHeight : ContDiff ℝ ∞ shiftHeight :=
  (contDiff_sigmoid.of_le le_top).comp (contDiff_id.add contDiff_const)

theorem deriv_shiftHeight_pos (y : ℝ) : 0 < deriv shiftHeight y := by
  have h : HasDerivAt shiftHeight (Real.sigmoid (y + 1) * (1 - Real.sigmoid (y + 1))) y :=
    (Real.hasDerivAt_sigmoid (y + 1)).comp_add_const y 1
  rw [h.deriv]
  exact mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))

/-- The shifted heights, as a change of height. -/
theorem shiftCollar_apply (y : S.carrier) (t : openUnitInterval) :
    shiftCollar c (y, t) = c (y, Skein.lineHeight.symm (Skein.lineHeight t + 1)) :=
  rfl

theorem shiftCollar_height (y : S.carrier) (s : ℝ) :
    shiftCollar c (y, height s) = c (y, height (s - 1)) := by
  rw [shiftCollar_apply, show height s = Skein.lineHeight.symm (-s) from rfl,
    Skein.lineHeight.apply_symm_apply, show height (s - 1) = Skein.lineHeight.symm (-(s - 1))
      from rfl]
  ring_nf

theorem range_shiftCollar : range (shiftCollar c) = range c := by
  refine (range_comp_subset_range _ _).antisymm (range_subset_iff.2 fun ⟨y, t⟩ =>
    ⟨(y, Skein.lineHeight.symm (Skein.lineHeight t - 1)), ?_⟩)
  refine (shiftCollar_apply y _).trans ?_
  rw [Skein.lineHeight.apply_symm_apply, sub_add_cancel, Skein.lineHeight.symm_apply_apply]

theorem image_shiftCollar_Ioi (t : openUnitInterval) :
    shiftCollar c '' (univ ×ˢ Ioi t) =
      c '' (univ ×ˢ Ioi (Skein.lineHeight.symm (Skein.lineHeight t + 1))) := by
  have hmono : ∀ u v : ℝ, Skein.lineHeight.symm u < Skein.lineHeight.symm v ↔ u < v :=
    fun u v => Real.sigmoid_lt_iff
  ext w
  constructor
  · rintro ⟨⟨y, u⟩, ⟨-, hu⟩, rfl⟩
    refine ⟨(y, _), ⟨mem_univ _, ?_⟩, (shiftCollar_apply y u).symm⟩
    rw [mem_Ioi] at hu ⊢
    rw [← Skein.lineHeight.symm_apply_apply t, ← Skein.lineHeight.symm_apply_apply u, hmono] at hu
    rw [hmono]
    linarith
  · rintro ⟨⟨y, v⟩, ⟨-, hv⟩, rfl⟩
    refine ⟨(y, Skein.lineHeight.symm (Skein.lineHeight v - 1)), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_Ioi] at hv ⊢
      rw [← Skein.lineHeight.symm_apply_apply v, hmono] at hv
      rw [← Skein.lineHeight.symm_apply_apply t, hmono]
      linarith
    · rw [shiftCollar_apply, Skein.lineHeight.apply_symm_apply, sub_add_cancel,
        Skein.lineHeight.symm_apply_apply]

variable (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
  (standardHandlebodyOrientation genera) c)

include hc in
/-- The shifted collar is a collar. -/
theorem isBoundaryCollar_shiftCollar :
    IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
      (standardHandlebodyOrientation genera) (shiftCollar c) := by
  let φ : openUnitInterval ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ openUnitInterval :=
    Skein.lineHeight.trans (({ toEquiv := Equiv.addRight (1 : ℝ)
                               contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
                               contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff } :
      ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).trans Skein.lineHeight.symm)
  let r : (S.carrier × openUnitInterval) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (S.carrier × openUnitInterval) := (Diffeomorph.refl (𝓡 2) S.carrier ∞).prodCongr φ
  have hr : shiftCollar c = c ∘ r := funext fun ⟨y, t⟩ => rfl
  have ho := Skein.isOrientationPreserving_reparam S.orientation contMDiff_shiftHeight
    shiftHeight_mem deriv_shiftHeight_pos
  exact
    { contMDiff := hr ▸ hc.contMDiff.comp r.contMDiff
      bijective_mfderiv := fun q => (hc.isOrientationPreserving.comp ho
        (hc.contMDiff.mdifferentiable (by simp))
        (r.mdifferentiable (by simp)) q).bijective
      isOpenEmbedding := hr ▸ hc.isOpenEmbedding.comp r.toHomeomorph.isOpenEmbedding
      isOrientationPreserving := hc.isOrientationPreserving.comp ho
        (hc.contMDiff.mdifferentiable (by simp)) (r.mdifferentiable (by simp))
      isCompact_compl := fun t => by
        rw [image_shiftCollar_Ioi]
        exact hc.isCompact_compl _
      exists_disjoint := fun K hK => by
        obtain ⟨t, ht⟩ := hc.exists_disjoint K hK
        refine ⟨Skein.lineHeight.symm (Skein.lineHeight t - 1), ?_⟩
        rwa [image_shiftCollar_Ioi, Skein.lineHeight.apply_symm_apply, sub_add_cancel,
          Skein.lineHeight.symm_apply_apply] }

end Shift

variable {S : ClosedOrientedManifold 2} {p₀ : standardHandlebodyUnion genera}
  {c : S.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.reverse.orientation)
    (standardHandlebodyOrientation genera) c) (hp₀ : p₀ ∉ range c)

include hp₀ in
theorem notMem_range_shiftCollar : p₀ ∉ range (shiftCollar (S := S.reverse) c) :=
  range_shiftCollar (S := S.reverse) (c := c) ▸ hp₀

/-- The complement of the translate of the surface, read with the opposite orientation, beside the
handlebodies read backwards. -/
abbrev cutFilling : Bordism (ClosedOrientedManifold.empty 2) (S.reverse.disjointUnion S) :=
  (((complement (isBoundaryCollar_shiftCollar hc) (notMem_range_shiftCollar hp₀)).flip).sum
    (handlebodies (p₀ := p₀) hc).reverse).precomp LinkedBordism.emptyDouble fun z => isEmptyElim z

theorem shift_collarMap (y : S.carrier) (s : ℝ) :
    (reverseDomain (p₀ := p₀) (isBoundaryCollar_shiftCollar hc)).collarMap (y, s) =
      (reverseDomain (p₀ := p₀) hc).collarMap (y, s - 1) :=
  congrArg (fun w : standardHandlebodyUnion genera => (w : EuclideanSpace ℝ (Fin 3)) - p₀)
    (shiftCollar_height (S := S.reverse) (c := c) y s)

/-- The domain lies in the interior of the domain of the translate. -/
theorem carrier_subset_shift_inside :
    (reverseDomain (p₀ := p₀) hc).carrier ⊆
      (reverseDomain (p₀ := p₀) (isBoundaryCollar_shiftCollar hc)).inside := by
  rintro v ⟨q, hq, rfl⟩
  have hlt : height 0 < height (-1) := height_lt_iff.2 (by norm_num)
  refine ⟨⟨q, fun h => ?_, rfl⟩, ?_⟩
  · rw [image_shiftCollar_Ioi] at h
    refine hq (image_mono (Set.prod_mono Subset.rfl (Ioi_subset_Ioi ?_)) h)
    rw [show height 0 = Skein.lineHeight.symm (-0) from rfl,
      Skein.lineHeight.apply_symm_apply]
    exact (Real.sigmoid_lt_iff.2 (by norm_num)).le
  · rintro ⟨⟨y, s⟩, hs, h⟩
    obtain rfl : s = 0 := hs
    rw [shift_collarMap hc, zero_sub] at h
    refine hq ⟨(y, height (-1)), ⟨mem_univ _, hlt⟩, Subtype.ext ?_⟩
    exact sub_left_injective h

/-- Below the translate a point is in the domain or between the two surfaces. -/
theorem mem_carrier_or_of_shift {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ (reverseDomain (p₀ := p₀) (isBoundaryCollar_shiftCollar hc)).carrier) :
    v ∈ (reverseDomain (p₀ := p₀) hc).carrier ∨
      ∃ (y : S.carrier) (s : ℝ), s ∈ Icc (-1 : ℝ) 0 ∧
        (reverseDomain (p₀ := p₀) hc).collarMap (y, s) = v := by
  obtain ⟨q, hq, rfl⟩ := hv
  by_cases hqc : q ∈ range c
  · obtain ⟨⟨y, t⟩, rfl⟩ := hqc
    obtain ⟨s, rfl⟩ : ∃ s, height s = t :=
      ⟨-Skein.lineHeight t, by
        show Skein.lineHeight.symm (- -Skein.lineHeight t) = t
        rw [neg_neg, Skein.lineHeight.symm_apply_apply]⟩
    rw [image_shiftCollar_Ioi, mem_compl_iff, hc.injective.mem_set_image, mem_prod, mem_Ioi,
      show height 0 = Skein.lineHeight.symm (-0) from rfl, Skein.lineHeight.apply_symm_apply] at hq
    have hs : -1 ≤ s := by
      by_contra h
      exact hq ⟨mem_univ _, Real.sigmoid_lt_iff.2 (by linarith)⟩
    rcases le_or_gt 0 s with h | h
    · exact .inl (((reverseDomain (p₀ := p₀) hc).mem_carrier_iff (y, s)).2 h)
    · exact .inr ⟨y, s, ⟨hs, h.le⟩, rfl⟩
  · exact .inl ⟨q, fun h => hqc (image_subset_range _ _ h), rfl⟩

/-- The bent cylinder glued to the cut filling turned round is the three-sphere. -/
theorem exists_diffeomorph_cutSphere :
    ∃ Ψ : ((Bordism.bentCylinder S).comp (cutFilling hc hp₀).reverse).carrier
        ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ SphereThree,
      (∀ w : S.carrier × Icc (0 : ℝ) 1,
        Ψ (((Bordism.bentCylinder S).gluing (cutFilling hc hp₀).reverse).inl w) =
          toSphereThree ((reverseDomain (p₀ := p₀) hc).collarMap (w.1, (w.2 : ℝ) - 1))) ∧
      (∀ z, Ψ (((Bordism.bentCylinder S).gluing (cutFilling hc hp₀).reverse).inr (Sum.inl z)) =
          farPoint (((reverseDomain (isBoundaryCollar_shiftCollar hc)).outside
            (zero_mem_carrier _ (notMem_range_shiftCollar hp₀))
            (zero_notMem_range _ (notMem_range_shiftCollar hp₀))).val z)) ∧
      (∀ z, Ψ (((Bordism.bentCylinder S).gluing (cutFilling hc hp₀).reverse).inr (Sum.inr z)) =
          toSphereThree ((reverseDomain (p₀ := p₀) hc).val z)) ∧
      IsOrientationPreserving
        ((Bordism.bentCylinder S).comp (cutFilling hc hp₀).reverse).orientation
        (ManifoldOrientation.sphere 3) Ψ := by
  let D := reverseDomain (p₀ := p₀) hc
  let hc' := isBoundaryCollar_shiftCollar hc
  let hp' := notMem_range_shiftCollar hp₀
  let D' := reverseDomain (p₀ := p₀) hc'
  let O := D'.outside (zero_mem_carrier hc' hp') (zero_notMem_range hc' hp')
  have hD : ∀ y s, D'.collarMap (y, s) = D.collarMap (y, s - 1) := shift_collarMap hc
  set B := Bordism.bentCylinder S
  set M := cutFilling hc hp₀
  let f : S.carrier × Icc (0 : ℝ) 1 → SphereThree := fun w =>
    toSphereThree (D.collarMap (w.1, (w.2 : ℝ) - 1))
  let g : M.reverse.carrier → SphereThree :=
    Sum.elim (fun z => farPoint (O.val z)) fun z => toSphereThree (D.val z)
  let σ : (S.reverse.carrier ⊕ S.carrier) × ℝ → SphereThree := fun p =>
    Sum.elim (fun y => toSphereThree (D.collarMap (y, -1 * p.2 + -1)))
      (fun y => toSphereThree (D.collarMap (y, p.2))) p.1
  have hcm : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun q : S.carrier × ℝ => toSphereThree (D.collarMap q) := fun q =>
    (D.isLocalDiffeomorph_collarMap q).comp _ _ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  have hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ := by
    rintro ⟨y | y, s⟩
    · exact ((isLocalDiffeomorph_inl (M' := S.carrier) y).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s)).of_comp_right (f := Prod.map Sum.inl id)
          ((((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph y).prodMap
            (Neck.isLocalDiffeomorph_affine (by norm_num) (-1) s)).comp _ _ (hcm _))
    · exact ((isLocalDiffeomorph_inr (M' := S.reverse.carrier) y).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s)).of_comp_right (f := Prod.map Sum.inr id)
          (hcm (y, s))
  have hval : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 16 →
      Manifold.collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk u)) = u := fun u h0 h1 =>
    by
    rw [Manifold.halfLineCoord_mk, max_eq_left h0, Manifold.collarProfile_of_le h1]
  have hs₁ : ∀ (y : S.reverse.carrier ⊕ S.carrier) (s : ℝ), 0 ≤ s → s ≤ 1 / 16 →
      f (B.outCollar (y, Manifold.halfLineMk s)) = σ (y, -s) := fun y s h0 h => by
    rcases y with y | y
    · refine congrArg (fun v => toSphereThree (D.collarMap (y, v))) ?_
      show Manifold.collarProfile _ - 1 = _
      rw [hval _ h0 h]
      ring
    · refine congrArg (fun v => toSphereThree (D.collarMap (y, v))) ?_
      show 1 - Manifold.collarProfile _ - 1 = _
      simp only [id_eq]
      rw [hval _ h0 h]
      ring
  have hs₂ : ∀ (y : S.reverse.carrier ⊕ S.carrier) (s : ℝ), 0 ≤ s → s ≤ 1 / 16 →
      g (M.reverse.inCollar (y, Manifold.halfLineMk s)) = σ (y, s) := fun y s h0 _ => by
    rcases y with y | y
    · show farPoint (inversion (D'.collarMap
          (y, -Manifold.halfLineCoord (Manifold.halfLineMk s)))) =
        toSphereThree (D.collarMap (y, -1 * s + -1))
      rw [farPoint_inversion (fun h => zero_notMem_range hc' hp' ⟨_, h⟩), hD,
        Manifold.halfLineCoord_mk, max_eq_left h0]
      ring_nf
    · show toSphereThree (D.collarMap (y, Manifold.halfLineCoord (Manifold.halfLineMk s))) =
        toSphereThree (D.collarMap (y, s))
      rw [Manifold.halfLineCoord_mk, max_eq_left h0]
  have hint₁ : ∀ w ∈ (B.gluing M.reverse).away₁,
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f w := fun w hw =>
    ((((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph w.1).prodMap
      ((isLocalDiffeomorphAt_intervalVal (Bordism.mem_Ioo_of_away fun y hy => hw ⟨y, hy⟩)).comp _ _
        (Neck.isLocalDiffeomorph_affine one_ne_zero (-1) _))).comp _ _
      (hcm _)).congr_of_eventuallyEq (.of_forall fun v => by
        simp [f, comp_apply, Prod.map, sub_eq_add_neg])
  let gs : O.Space ⊕ D.Space → SphereThree :=
    Sum.elim (fun z => farPoint (O.val z)) fun z => toSphereThree (D.val z)
  have hO : ∀ z, (∀ y, O.collar (y, 0) ≠ z) →
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ gs (Sum.inl z) := fun z hz =>
    IsLocalDiffeomorphAt.of_comp_right (h := gs) (isLocalDiffeomorph_inl (M' := D.Space) z)
      ((O.isLocalDiffeomorphAt_val fun ⟨q, hq, e⟩ => hz q.1 (by
        cases q; cases hq; exact e)).comp _ _ (isLocalDiffeomorph_farPoint _))
  have hDl : ∀ z, (∀ y, D.collar (y, 0) ≠ z) →
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ gs (Sum.inr z) := fun z hz =>
    IsLocalDiffeomorphAt.of_comp_right (h := gs) (isLocalDiffeomorph_inr (M' := O.Space) z)
      ((D.isLocalDiffeomorphAt_val fun ⟨q, hq, e⟩ => hz q.1 (by
        cases q; cases hq; exact e)).comp _ _
        (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _))
  have hint₂ : ∀ w ∈ (B.gluing M.reverse).away₂,
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ g w := by
    rintro (z | z) hz
    · exact hO z fun y hy => hz ⟨Sum.inl y, congrArg Sum.inl hy⟩
    · exact hDl z fun y hy => hz ⟨Sum.inr y, congrArg Sum.inr hy⟩
  have hfi : Injective f := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (D.injective_collarMap (toSphereThree_injective h))
    exact Prod.ext h₁ (Subtype.ext (sub_left_injective h₂))
  have hfar : ∀ (z : O.Space) (v : EuclideanSpace ℝ (Fin 3)), farPoint (O.val z) = toSphereThree v →
      v ∉ D'.inside := fun z v h hv => by
    rcases eq_or_ne (O.val z) 0 with h0 | h0
    · rw [h0, farPoint_zero] at h
      exact toSphereThree_ne_northPole _ h.symm
    rw [← toSphereThree_inversion h0] at h
    exact (O.val_mem z).resolve_left h0 (toSphereThree_injective h ▸ hv)
  have hrefl : LeftInverse (GenusSum.reflectX : EuclideanSpace ℝ (Fin 3) → _)
      (GenusSum.reflectX : EuclideanSpace ℝ (Fin 3) → _) := fun u => by
    ext j; fin_cases j <;> simp [GenusSum.reflectX_apply]
  have hgi : Injective g := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (O.val_injective (hrefl.injective
        (antiStereoChart.symm.injOn (mem_univ _) (mem_univ _) h)))
    · exact absurd (carrier_subset_shift_inside hc (D.val_mem b)) (hfar a _ h)
    · exact absurd (carrier_subset_shift_inside hc (D.val_mem a)) (hfar b _ h.symm)
    · exact congrArg Sum.inr (D.val_injective (toSphereThree_injective h))
  have hmeet : ∀ a b, f a = g b → ∃ y, a = B.outCollar (y, 0) ∧ b = M.reverse.inCollar (y, 0) := by
    rintro ⟨x, t⟩ (z | z) h
    · have hout := hfar z _ h.symm
      rw [show D.collarMap (x, (t : ℝ) - 1) = D'.collarMap (x, t) from (hD x t).symm,
        D'.collarMap_mem_inside_iff, not_lt] at hout
      have ht : (t : ℝ) = 0 := le_antisymm hout t.2.1
      refine ⟨Sum.inl x, ?_, congrArg Sum.inl (O.val_injective ?_)⟩
      · have e₀ : (x, t) = Manifold.cylinderCollarBot S.carrier (x, 0) :=
          by rw [Manifold.cylinderCollarBot_zero]; exact Prod.ext rfl (Subtype.ext ht)
        exact e₀
      · show O.val z = inversion (D'.collarMap (x, -Manifold.halfLineCoord 0))
        have h0 : O.val z ≠ 0 := fun e => by
          change toSphereThree _ = farPoint (O.val z) at h
          rw [e, farPoint_zero] at h
          exact toSphereThree_ne_northPole _ h
        change toSphereThree _ = farPoint (O.val z) at h
        rw [← toSphereThree_inversion h0] at h
        rw [Manifold.halfLineCoord_eq_zero.2 rfl, neg_zero, hD, ← ht,
          toSphereThree_injective h, inversion_inversion]
    · have e : D.collarMap (x, (t : ℝ) - 1) = D.val z := toSphereThree_injective h
      have ht : (t : ℝ) = 1 :=
        le_antisymm t.2.2 (sub_nonneg.1 ((D.mem_carrier_iff _).1 (e ▸ D.val_mem z)))
      refine ⟨Sum.inr x, ?_, congrArg Sum.inr (D.val_injective ?_)⟩
      · have e₀ : (x, t) = Manifold.cylinderCollarTop S.carrier (x, 0) :=
          by rw [Manifold.cylinderCollarTop_zero]; exact Prod.ext rfl (Subtype.ext ht)
        exact e₀
      · show D.val z = D.collarMap (x, Manifold.halfLineCoord 0)
        rw [Manifold.halfLineCoord_eq_zero.2 rfl, ← e, ht, sub_self]
  have hcover : ∀ q, q ∈ range f ∨ q ∈ range g := fun q => by
    rcases eq_or_ne q northPole with rfl | hq
    · exact .inr ⟨Sum.inl ⟨0, .inl rfl⟩, farPoint_zero⟩
    rw [← toSphereThree_ofSphereThree hq]
    set v := ofSphereThree q
    by_cases hv : v ∈ D.carrier
    · exact .inr ⟨Sum.inr ⟨v, hv⟩, rfl⟩
    by_cases hv' : v ∈ D'.inside
    · obtain ⟨y, s, ⟨h1, h2⟩, hys⟩ := (mem_carrier_or_of_shift hc hv'.1).resolve_left hv
      refine .inl ⟨(y, ⟨s + 1, by linarith, by linarith⟩), ?_⟩
      simp [f, ← hys, D]
    · have h0 : v ≠ 0 := fun e => hv (e ▸ zero_mem_carrier hc hp₀)
      refine .inr ⟨Sum.inl ⟨inversion v, .inr ?_⟩, farPoint_inversion h0⟩
      rwa [inversion_inversion]
  obtain ⟨Ψ, hl, hr⟩ := Bordism.exists_diffeomorph_comp_of_closed B M.reverse hint₁ hint₂
    (fun y => hσ (y, 0)) hs₁ hs₂ hfi hgi hmeet hcover
  have hp : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) D.collarMap := isOrientationPreserving_collarMap hc
  refine ⟨Ψ, hl, fun z => hr _, fun z => hr _,
    Manifold.CollarGluing.isOrientationPreserving_of_away _
      (hc₁ := B.isOrientationPreserving_gluing₁ M.reverse)
      (hc₂ := B.isOrientationReversing_gluing₂ M.reverse) Ψ.isLocalDiffeomorph
      (fun w _ => PreservesOrientationAt.congr ?_ (.of_forall hl))
      fun w hw => PreservesOrientationAt.congr ?_ (.of_forall hr)⟩
  · have hv : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : Icc (0 : ℝ) 1 => (t : ℝ) - 1 :=
      ((contDiff_id.sub contDiff_const).contMDiff).comp contMDiff_subtypeVal_Icc
    refine PreservesOrientationAt.comp (g := toSphereThree)
      (preservesOrientationAt_toSphereThree _)
      (PreservesOrientationAt.comp (g := D.collarMap) (hp _)
        ((isOrientationPreserving_id S.orientation).prodMap
        (fun t => (preservesOrientationAt_line_of_deriv_pos (g := fun s : ℝ => s - 1)
            (by simp)).comp
          (isOrientationPreserving_intervalVal t)
          ((differentiableAt_id.sub_const _).mdifferentiableAt)
          (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero))
        mdifferentiable_id (hv.mdifferentiable (by simp)) w)
        ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap (hv.mdifferentiableAt (by simp))))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp)).comp w
        (mdifferentiableAt_id.prodMap (hv.mdifferentiableAt (by simp))))
  · have ho : (cutFilling hc hp₀).reverse.orientation = O.orientation.sum D.orientation := by
      show -((-O.orientation).sum (-D.orientation)) = _
      rw [ManifoldOrientation.neg_sum, neg_neg, neg_neg]
    rw [ho]
    rcases w with z | z
    · have hm : MDifferentiableAt (collarModel 2) (𝓡 3) gs (Sum.inl z) :=
        (hO z fun y hy => hw ⟨Sum.inl y, congrArg Sum.inl hy⟩).mdifferentiableAt (by simp)
      have h : PreservesOrientationAt (O.orientation.sum D.orientation)
          (ManifoldOrientation.sphere 3) gs (Sum.inl z) :=
        PreservesOrientationAt.of_comp_right (f := Sum.inl) (g := gs) (x := z)
          (O.orientation.isOrientationPreserving_inl D.orientation z)
          (PreservesOrientationAt.comp (g := farPoint) (isOrientationPreserving_farPoint _)
            (O.isOrientationPreserving_val z)
            (isLocalDiffeomorph_farPoint.mdifferentiable (by simp) _)
            ((O.contMDiff_val z).mdifferentiableAt (by simp)))
          hm (mdifferentiableAt_inl z)
      exact h
    · have hm : MDifferentiableAt (collarModel 2) (𝓡 3) gs (Sum.inr z) :=
        (hDl z fun y hy => hw ⟨Sum.inr y, congrArg Sum.inr hy⟩).mdifferentiableAt (by simp)
      have h : PreservesOrientationAt (O.orientation.sum D.orientation)
          (ManifoldOrientation.sphere 3) gs (Sum.inr z) :=
        PreservesOrientationAt.of_comp_right (f := Sum.inr) (g := gs) (x := z)
          (O.orientation.isOrientationPreserving_inr D.orientation z)
          (PreservesOrientationAt.comp (g := toSphereThree) (preservesOrientationAt_toSphereThree _)
            (D.isOrientationPreserving_val z) (contMDiff_toSphereThree.mdifferentiableAt (by simp))
            ((D.contMDiff_val z).mdifferentiableAt (by simp)))
          hm (mdifferentiableAt_inr z)
      exact h

end Canon.StandardPair

end
