import Canon.Skein.Algebra.Stacking
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

noncomputable section

open Set Kauffman
open scoped Pointwise Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace StackingSurjective

section Union

variable {M : Type*} [TopologicalSpace M]

/-- The union of two framed links whose thickened annuli are pairwise disjoint: the components of
both, `L₁`'s first. -/
def union (L₁ L₂ : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, L₁.toFun k₁ x₁ ≠ L₂.toFun k₂ x₂) :
    FramedLink M where
  ι := L₁.ι ⊕ L₂.ι
  toFun := Sum.elim L₁.toFun L₂.toFun
  injective := by
    rintro ⟨k | k, x⟩ ⟨l | l, y⟩ hxy
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (L₁.injective (a₁ := (k, x)) (a₂ := (l, y)) hxy)
      rfl
    · exact absurd hxy (h k x l y)
    · exact absurd hxy.symm (h l y k x)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (L₂.injective (a₁ := (k, x)) (a₂ := (l, y)) hxy)
      rfl

/-- The ribbon of the union of two framed links is the union of their ribbons. -/
theorem ribbon_union (L₁ L₂ : FramedLink M) (h : ∀ k₁ x₁ k₂ x₂, L₁.toFun k₁ x₁ ≠ L₂.toFun k₂ x₂) :
    (union L₁ L₂ h).ribbon = L₁.ribbon ∪ L₂.ribbon := by
  ext x
  constructor
  · rintro ⟨k | k, θ, s, rfl⟩
    · exact Or.inl ⟨k, θ, s, rfl⟩
    · exact Or.inr ⟨k, θ, s, rfl⟩
  · rintro (⟨k, θ, s, rfl⟩ | ⟨k, θ, s, rfl⟩)
    · exact ⟨Sum.inl k, θ, s, rfl⟩
    · exact ⟨Sum.inr k, θ, s, rfl⟩

/-- The ribbon of the image of a framed link under a homeomorphism `e` is the image of its
ribbon. -/
theorem image_ribbon (e : M ≃ₜ M) (L : FramedLink M) :
    (e : C(M, M)) '' L.ribbon = (L.map e).ribbon := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩

/-- The empty framed link has an empty ribbon. -/
theorem ribbon_empty : (FramedLink.empty M).ribbon = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => k.elim

end Union

/-- The order isomorphism `ℝ ≃ (-1,1)` of `orderIsoIooNegOneOne`, as a homeomorphism. -/
def heightHomeo : ℝ ≃ₜ 𝕀 := (orderIsoIooNegOneOne ℝ).toHomeomorph

/-- The height `0` of `(-1,1)`. -/
def zeroHeight : 𝕀 := ⟨0, by norm_num, by norm_num⟩

/-- Above the preimage of the height `0`, `heightHomeo` takes positive heights. -/
theorem zero_lt_heightHomeo {y : ℝ} (hy : heightHomeo.symm zeroHeight < y) :
    (0 : ℝ) < (heightHomeo y : ℝ) := by
  unfold heightHomeo at hy ⊢
  rw [OrderIso.coe_toHomeomorph_symm] at hy
  have h := (orderIsoIooNegOneOne ℝ).strictMono hy
  rw [OrderIso.apply_symm_apply] at h
  rw [OrderIso.coe_toHomeomorph]
  exact Subtype.coe_lt_coe.2 h

/-- Below the preimage of the height `0`, `heightHomeo` takes negative heights. -/
theorem heightHomeo_lt_zero {y : ℝ} (hy : y < heightHomeo.symm zeroHeight) :
    (heightHomeo y : ℝ) < 0 := by
  unfold heightHomeo at hy ⊢
  rw [OrderIso.coe_toHomeomorph_symm] at hy
  have h := (orderIsoIooNegOneOne ℝ).strictMono hy
  rw [OrderIso.apply_symm_apply] at h
  rw [OrderIso.coe_toHomeomorph]
  exact Subtype.coe_lt_coe.2 h

/-- The shift `s ↦ e(e⁻¹ s + c)` of `(-1,1)`, `e = heightHomeo`. -/
def shift (c : ℝ) : 𝕀 ≃ₜ 𝕀 :=
  heightHomeo.symm.trans ((Homeomorph.addRight c).trans heightHomeo)

variable (F : Type*) [TopologicalSpace F]

/-- The vertical push `(x, s) ↦ (x, e(e⁻¹ s + c))` of `F × (-1,1)`. -/
def push (c : ℝ) : F × 𝕀 ≃ₜ F × 𝕀 :=
  (Homeomorph.refl F).prodCongr (shift c)

/-- The pushes `push F (t c)`, `t ∈ [0,1]`: a homotopy from the identity to `push F c` through
homeomorphisms. -/
def pushHomotopy (c : ℝ) :
    (ContinuousMap.id (F × 𝕀)).HomotopyWith (push F c : C(F × 𝕀, F × 𝕀))
      (fun f => ∃ e : F × 𝕀 ≃ₜ F × 𝕀, ⇑e = ⇑f) where
  toFun q := (q.2.1, heightHomeo (heightHomeo.symm q.2.2 + (q.1 : ℝ) * c))
  continuous_toFun := continuous_snd.fst.prodMk (heightHomeo.continuous.comp
    ((heightHomeo.symm.continuous.comp continuous_snd.snd).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
  map_zero_left x := by
    simp only [Set.Icc.coe_zero, zero_mul, add_zero, Homeomorph.apply_symm_apply,
      ContinuousMap.id_apply]
  map_one_left x := by
    simp only [Set.Icc.coe_one, one_mul]
    rfl
  prop' t := ⟨push F ((t : ℝ) * c), rfl⟩

/-- Every framed link is isotopic to its vertical push. -/
theorem isotopic_map_push (c : ℝ) (L : FramedLink (F × 𝕀)) : L.Isotopic (L.map (push F c)) :=
  ⟨(push F c : C(F × 𝕀, F × 𝕀)), ⟨pushHomotopy F c⟩, image_ribbon (push F c) L⟩

/-- The thickened annuli of a framed link form a compact set. -/
theorem isCompact_thickening {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    IsCompact (⋃ k, range (L.toFun k)) :=
  isCompact_iUnion fun k => isCompact_range (L.toFun k).continuous

/-- Every framed link of `F × (-1,1)` is isotopic to one whose thickened annuli lie at positive
height. -/
theorem exists_isotopic_pos (L : FramedLink (F × 𝕀)) :
    ∃ L' : FramedLink (F × 𝕀), L.Isotopic L' ∧ ∀ k x, (0 : ℝ) < ((L'.toFun k x).2 : ℝ) := by
  obtain ⟨b, hb⟩ := (isCompact_thickening L).bddBelow_image
    (f := fun p : F × 𝕀 => heightHomeo.symm p.2)
    (heightHomeo.symm.continuous.comp continuous_snd).continuousOn
  refine ⟨L.map (push F (heightHomeo.symm zeroHeight - b + 1)), isotopic_map_push F _ L,
    fun k x => ?_⟩
  have hp : b ≤ heightHomeo.symm (L.toFun k x).2 := hb ⟨_, mem_iUnion.2 ⟨k, x, rfl⟩, rfl⟩
  have hy : heightHomeo.symm zeroHeight <
      heightHomeo.symm (L.toFun k x).2 + (heightHomeo.symm zeroHeight - b + 1) := by
    linarith
  exact zero_lt_heightHomeo hy

/-- Every framed link of `F × (-1,1)` is isotopic to one whose thickened annuli lie at negative
height. -/
theorem exists_isotopic_neg (L : FramedLink (F × 𝕀)) :
    ∃ L' : FramedLink (F × 𝕀), L.Isotopic L' ∧ ∀ k x, ((L'.toFun k x).2 : ℝ) < 0 := by
  obtain ⟨b, hb⟩ := (isCompact_thickening L).bddAbove_image
    (f := fun p : F × 𝕀 => heightHomeo.symm p.2)
    (heightHomeo.symm.continuous.comp continuous_snd).continuousOn
  refine ⟨L.map (push F (heightHomeo.symm zeroHeight - b - 1)), isotopic_map_push F _ L,
    fun k x => ?_⟩
  have hp : heightHomeo.symm (L.toFun k x).2 ≤ b := hb ⟨_, mem_iUnion.2 ⟨k, x, rfl⟩, rfl⟩
  have hy : heightHomeo.symm (L.toFun k x).2 + (heightHomeo.symm zeroHeight - b - 1) <
      heightHomeo.symm zeroHeight := by
    linarith
  exact heightHomeo_lt_zero hy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- `[L₁] · [L₂] = [L]` for some framed link `L`, for every two framed links `L₁`, `L₂`. -/
theorem exists_of_mul_of (L₁ L₂ : FramedLink (F × 𝕀)) :
    ∃ L, SkeinAlgebra.of F o R A L₁ * SkeinAlgebra.of F o R A L₂ = SkeinAlgebra.of F o R A L := by
  obtain ⟨L₁', h₁, hp⟩ := exists_isotopic_pos F L₁
  obtain ⟨L₂', h₂, hn⟩ := exists_isotopic_neg F L₂
  have hd : ∀ k₁ x₁ k₂ x₂, L₁'.toFun k₁ x₁ ≠ L₂'.toFun k₂ x₂ := fun k₁ x₁ k₂ x₂ he => by
    have h1 := hp k₁ x₁
    rw [he] at h1
    linarith [hn k₂ x₂]
  refine ⟨union L₁' L₂' hd, ?_⟩
  have e₁ : SkeinAlgebra.of F o R A L₁ = SkeinAlgebra.of F o R A L₁' := by
    unfold SkeinAlgebra.of
    rw [Quot.sound h₁]
  have e₂ : SkeinAlgebra.of F o R A L₂ = SkeinAlgebra.of F o R A L₂' := by
    unfold SkeinAlgebra.of
    rw [Quot.sound h₂]
  rw [e₁, e₂]
  unfold SkeinAlgebra.of
  rw [← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨L₁', L₂', union L₁' L₂' hd,
    fun _ ⟨k, θ, s, hx⟩ => hx ▸ hp k _, fun _ ⟨k, θ, s, hx⟩ => hx ▸ hn k _,
    ribbon_union L₁' L₂' hd, rfl, rfl⟩)

/-- The class of the empty link is `1`. -/
theorem of_empty : SkeinAlgebra.of F o R A (FramedLink.empty _) = 1 := by
  unfold SkeinAlgebra.of
  rw [← map_one (RingQuot.mkAlgHom R (stackRel F o R A))]
  exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨_, ribbon_empty, rfl, rfl⟩))

/-- The element `[L]` of the skein algebra is the image under `SkeinAlgebra.ofSkeinModule` of the
class of the framed link `L` in the skein module. -/
theorem of_eq_ofSkeinModule (L : FramedLink (F × 𝕀)) :
    SkeinAlgebra.of F o R A L = SkeinAlgebra.ofSkeinModule F o R A
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) := by
  simp only [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
  rfl

/-- The classes `[L]` of framed links span the skein algebra `K_A(F)` as an `R`-module. -/
theorem mem_span_range_of (x : SkeinAlgebra F o R A) :
    x ∈ Submodule.span R (range (SkeinAlgebra.of F o R A)) := by
  set S := Submodule.span R (range (SkeinAlgebra.of F o R A))
  have hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
    intro a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨L₁, rfl⟩, _, ⟨L₂, rfl⟩, rfl⟩
    obtain ⟨L, hL⟩ := exists_of_mul_of F o R A L₁ L₂
    change SkeinAlgebra.of F o R A L₁ * SkeinAlgebra.of F o R A L₂ ∈ S
    rw [hL]
    exact Submodule.subset_span ⟨L, rfl⟩
  have hone : (1 : SkeinAlgebra F o R A) ∈ S := by
    rw [← of_empty F o R A]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective R (stackRel F o R A) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r hone
  | grade1 c =>
    refine Submodule.subset_span ⟨c.out, ?_⟩
    unfold SkeinAlgebra.of
    rw [Quot.out_eq]
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact S.add_mem ha hb

/-- The linear map `K_A(F × (-1,1)) → K_A(F)`, `[L] ↦ [L]`, is surjective, for every ring `R`
and every unit `A`, with no hypothesis beyond the standing binders. -/
theorem ofSkeinModule_surjective : Function.Surjective (SkeinAlgebra.ofSkeinModule F o R A) := by
  intro x
  have hle : Submodule.span R (range (SkeinAlgebra.of F o R A)) ≤
      LinearMap.range (SkeinAlgebra.ofSkeinModule F o R A) := by
    rw [Submodule.span_le]
    rintro _ ⟨L, rfl⟩
    exact ⟨_, (of_eq_ofSkeinModule F o R A L).symm⟩
  exact hle (mem_span_range_of F o R A x)

/-- The surjective half of the due on `Kauffman.SkeinAlgebraNegOne`: the map
`SkeinAlgebra.ofSkeinModule F o ℂ (-1)` from the skein module at `-1` onto
`Kauffman.SkeinAlgebraNegOne F o` is surjective, with no hypothesis. Its injectivity, the other
half of the due that it is bijective, is not proved here.
Catalogue: qt-def-stacking-product-on-a-skein-algebra. -/
theorem ofSkeinModule_negOne_surjective :
    Function.Surjective (SkeinAlgebra.ofSkeinModule F o ℂ (-1)) :=
  ofSkeinModule_surjective F o ℂ (-1)

/-- The model space `ℝ × ℝ` of the plane has dimension `2`. -/
theorem fact_finrank_plane : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) :=
  ⟨by simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]⟩

attribute [local instance] fact_finrank_plane

/-- An orientation of the open thickening `(ℝ × ℝ) × (-1,1)` of the plane: one chart (the
product of the identity and the inclusion of `(-1,1)`), oriented by the orientation of Mathlib's
`Module.finBasis` of `(ℝ × ℝ) × ℝ` at every point. -/
noncomputable def planeThickOrientation :
    ManifoldOrientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × 𝕀) :=
  ManifoldOrientation.ofSingleChart (fun _ _ => rfl) (Module.finBasis ℝ ((ℝ × ℝ) × ℝ)).orientation

/-- `ofSkeinModule_negOne_surjective` at a built non-empty surface: for the plane `ℝ × ℝ` with
the orientation `planeThickOrientation` of `(ℝ × ℝ) × (-1,1)`, the map from the skein module at
`-1` onto `Kauffman.SkeinAlgebraNegOne` is surjective. -/
theorem ofSkeinModule_negOne_surjective_plane :
    Function.Surjective (SkeinAlgebra.ofSkeinModule (ℝ × ℝ) planeThickOrientation ℂ (-1)) :=
  ofSkeinModule_negOne_surjective (ℝ × ℝ) planeThickOrientation

end StackingSurjective
