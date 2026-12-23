/-
Tests of linked bordisms.
-/
import Canon.Published2.LinkedBordism
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.Bordism.ExtendedGluingAssociative
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.Links2.FramedLink.Isotopy
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.FurtherNotions.CylinderAction.MovedLink
import Canon.Lemmas.Skein.NonemptyLink
import Canon.Published2.Bordism.Cylinder
import Canon.Published2.Bordism.DisjointUnion
import Canon.Published2.Bordism.Reparametrise

/-!
# Tests of linked bordisms

* Equivalence is an equivalence relation; with the empty link it is the equivalence of bordisms
  and the equality of the weights, and isotopic links give equivalent linked bordisms.
* The composite is the gluing of extended bordisms with the union of the two links, and every such
  gluing is equivalent to it.  Up to equivalence the composition is associative, has the cylinders
  as units, and respects equivalence.  On the torus three cylinders without links compose with the
  correction `1`.
* The numbers of components of links add up in composites and disjoint unions.
* A mapping cylinder composed behind a linked bordism is another parametrisation of its outgoing
  boundary, when the diffeomorphism respects the Lagrangian subspaces.
* Reversal is an involution and exchanges the two pieces of a composite.
* Without weight and link, the mapping cylinders, the other parametrisations, the disjoint unions
  and the reversals are those of oriented bordisms.
* The 3-sphere of a given weight with a link of one component is a linked bordism; it is equivalent
  neither to the 3-sphere without link nor to that of another weight.
-/

namespace Published2.LinkedBordism

open scoped Manifold ContDiff
open BordismB Skein Set

section Equivalence

variable {M N P : ExtendedSurface} {W W' W'' : LinkedBordism M N}

/-- Equivalence in terms of identifications of collared bordisms. -/
theorem isEquivalent_iff_exists_isBordismEquiv :
    W.IsEquivalent W' ↔ W.weight = W'.weight ∧
      ∃ ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier,
        CGP.IsBordismEquiv W.toBordismB W'.toBordismB ψ ∧
          ψ '' (W.link : Set W.toBordismB.carrier) = W'.link :=
  ⟨fun ⟨hw, ψ, ho, hin, hout, hL⟩ => ⟨hw, ψ, ⟨ho, hin, hout⟩, hL⟩,
    fun ⟨hw, ψ, ⟨ho, hin, hout⟩, hL⟩ => ⟨hw, ψ, ho, hin, hout, hL⟩⟩

/-- A linked bordism is equivalent to itself. -/
theorem IsEquivalent.refl (W : LinkedBordism M N) : W.IsEquivalent W :=
  ⟨rfl, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, image_id _⟩

/-- Equivalence is symmetric. -/
theorem IsEquivalent.symm (h : W.IsEquivalent W') : W'.IsEquivalent W := by
  rw [isEquivalent_iff_exists_isBordismEquiv] at h ⊢
  obtain ⟨hw, ψ, hψ, hL⟩ := h
  refine ⟨hw.symm, ψ.symm, hψ.symm, ?_⟩
  rw [← hL, image_image]
  simp

/-- Equivalence is transitive. -/
theorem IsEquivalent.trans (h : W.IsEquivalent W') (h' : W'.IsEquivalent W'') :
    W.IsEquivalent W'' := by
  rw [isEquivalent_iff_exists_isBordismEquiv] at h h' ⊢
  obtain ⟨hw, ψ, hψ, hL⟩ := h
  obtain ⟨hw', φ, hφ, hL'⟩ := h'
  refine ⟨hw.trans hw', ψ.trans φ, hψ.trans hφ, ?_⟩
  rw [← hL', ← hL, image_image]
  rfl

/-- **Equivalence is an equivalence relation.** -/
theorem equivalence_isEquivalent : Equivalence (IsEquivalent (M := M) (N := N)) :=
  ⟨IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩

/-- Without links, linked bordisms are equivalent when the bordisms are and the weights agree. -/
theorem isEquivalent_iff_of_link_eq_empty (hW : (W.link : Set W.toBordismB.carrier) = ∅)
    (hW' : (W'.link : Set W'.toBordismB.carrier) = ∅) :
    W.IsEquivalent W' ↔ W.weight = W'.weight ∧ W.toBordismB.Equiv W'.toBordismB := by
  refine and_congr_right fun _ => exists_congr fun ψ => ?_
  rw [hW, hW', image_empty]
  simp

/-- **Isotopic links give equivalent linked bordisms.** -/
theorem isEquivalent_of_isotopicB (W : ExtendedBordismB M N)
    {L L' : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier} (h : L.IsotopicB L') :
    (⟨W, L⟩ : LinkedBordism M N).IsEquivalent ⟨W, L'⟩ :=
  isEquivalent_iff_exists_isBordismEquiv.2 ⟨rfl, exists_isBordismEquiv_of_isotopicB h⟩

/-- Equivalent linked bordisms have links with equally many components. -/
theorem IsEquivalent.numComponentsB_eq (h : W.IsEquivalent W') :
    W.link.numComponentsB = W'.link.numComponentsB := by
  obtain ⟨-, ψ, -, -, -, hL⟩ := h
  exact (FramedLink.numComponents_eq_of_image_of_injective ψ.continuous ψ.injective hL.symm).symm

end Equivalence

section Composition

variable {M N P Q : ExtendedSurface}

/-- The composite is a gluing of the two extended bordisms, the first one first. -/
theorem isGluing_comp (W₁ : LinkedBordism M N) (W₂ : LinkedBordism N P) :
    W₁.toExtendedBordismB.IsGluing W₂.toExtendedBordismB (W₁.comp W₂).toExtendedBordismB
      (W₁.toBordismB.glueInl W₂.toBordismB) (W₁.toBordismB.glueInr W₂.toBordismB) :=
  ⟨isGluing_glue _ _, _, N.isIntersectionForm_intersectionForm, rfl⟩

/-- **Every gluing is equivalent to the composite**: a linked bordism whose extended bordism is a
gluing of those of `W₁` and `W₂`, and whose link is the union of the two links. -/
theorem isEquivalent_comp {W₁ : LinkedBordism M N} {W₂ : LinkedBordism N P}
    {X : LinkedBordism M P} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    (h : W₁.toExtendedBordismB.IsGluing W₂.toExtendedBordismB X.toExtendedBordismB j₁ j₂)
    (hL : (X.link : Set X.toBordismB.carrier) =
      j₁ '' (W₁.link : Set W₁.toBordismB.carrier) ∪ j₂ '' (W₂.link : Set W₂.toBordismB.carrier)) :
    X.IsEquivalent (W₁.comp W₂) := by
  rw [isEquivalent_iff_exists_isBordismEquiv]
  obtain ⟨ψ, hψ, h₁, h₂⟩ := h.1.exists_isBordismEquiv (isGluing_comp W₁ W₂).1
  refine ⟨h.weight_eq_weight (isGluing_comp W₁ W₂), ψ, hψ, ?_⟩
  rw [hL, image_union, image_image, image_image]
  simp only [h₁, h₂]
  rfl

/-- **The composition respects equivalence.** -/
theorem IsEquivalent.comp {W₁ W₁' : LinkedBordism M N} {W₂ W₂' : LinkedBordism N P}
    (h₁ : W₁.IsEquivalent W₁') (h₂ : W₂.IsEquivalent W₂') :
    (W₁.comp W₂).IsEquivalent (W₁'.comp W₂') := by
  obtain ⟨hw₁, ψ₁, hψ₁, hL₁⟩ := isEquivalent_iff_exists_isBordismEquiv.1 h₁.symm
  obtain ⟨hw₂, ψ₂, hψ₂, hL₂⟩ := isEquivalent_iff_exists_isBordismEquiv.1 h₂.symm
  have hg := isGluing_comp W₁ W₂
  refine isEquivalent_comp (W₁ := W₁') (W₂ := W₂')
    ⟨(hg.1.congr_left hψ₁).congr_right hψ₂, _, N.isIntersectionForm_intersectionForm, ?_⟩ ?_
  · rw [hg.weight_eq N.isIntersectionForm_intersectionForm,
      Equiv.pushLagrangian_eq ⟨ψ₁, hψ₁⟩, Equiv.pullLagrangian_eq ⟨ψ₂, hψ₂⟩]
    exact congrArg₂ (fun a b : ℤ => a + b - _) hw₁.symm hw₂.symm
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (image_comp _ ψ₁ _).symm (image_comp _ ψ₂ _).symm)
    rw [hL₁, hL₂]
    rfl

/-- In a gluing of a gluing of `W₁` and `W₂` with `W₃`, the union of the three links is the union
of the link of `W₁` and of the link of a gluing of `W₂` and `W₃`. -/
private theorem link_eq_of_gluings {W₁ : LinkedBordism M N} {W₂ : LinkedBordism N P}
    {W₃ : LinkedBordism P Q} {A : LinkedBordism M P} {B : LinkedBordism N Q} {X : LinkedBordism M Q}
    {i₁ : W₁.toBordismB.carrier → A.toBordismB.carrier}
    {i₂ : W₂.toBordismB.carrier → A.toBordismB.carrier}
    {l₂ : W₂.toBordismB.carrier → B.toBordismB.carrier}
    {l₃ : W₃.toBordismB.carrier → B.toBordismB.carrier}
    {k : A.toBordismB.carrier → X.toBordismB.carrier}
    {k₃ : W₃.toBordismB.carrier → X.toBordismB.carrier}
    (h₁ : IsGluing W₁.toBordismB W₂.toBordismB A.toBordismB i₁ i₂)
    (hA : (A.link : Set A.toBordismB.carrier) =
      i₁ '' (W₁.link : Set W₁.toBordismB.carrier) ∪ i₂ '' (W₂.link : Set W₂.toBordismB.carrier))
    (h₂ : IsGluing W₂.toBordismB W₃.toBordismB B.toBordismB l₂ l₃)
    (hB : (B.link : Set B.toBordismB.carrier) =
      l₂ '' (W₂.link : Set W₂.toBordismB.carrier) ∪ l₃ '' (W₃.link : Set W₃.toBordismB.carrier))
    (h : IsGluing A.toBordismB W₃.toBordismB X.toBordismB k k₃)
    (hX : (X.link : Set X.toBordismB.carrier) =
      k '' (A.link : Set A.toBordismB.carrier) ∪ k₃ '' (W₃.link : Set W₃.toBordismB.carrier)) :
    (X.link : Set X.toBordismB.carrier) =
      (k ∘ i₁) '' (W₁.link : Set W₁.toBordismB.carrier) ∪
        h₂.desc (k ∘ i₂) k₃ '' (B.link : Set B.toBordismB.carrier) := by
  have hs : ∀ y, (k ∘ i₂) (W₂.toBordismB.outCollar (Manifold.halfLineMk 0, y)) =
      k₃ (W₃.toBordismB.inCollar (Manifold.halfLineMk 0, y)) := fun y =>
    (congrArg k (h₁.apply_outEnd y)).trans ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩)
  rw [hX, hA, hB, image_union, image_union, union_assoc, image_image, image_image, image_image,
    image_image]
  simp only [h₂.desc_left, h₂.desc_right hs, Function.comp_apply]

/-- **The composition is associative** up to equivalence. -/
theorem comp_assoc (W₁ : LinkedBordism M N) (W₂ : LinkedBordism N P) (W₃ : LinkedBordism P Q) :
    ((W₁.comp W₂).comp W₃).IsEquivalent (W₁.comp (W₂.comp W₃)) :=
  isEquivalent_comp ((isGluing_comp W₁ W₂).assoc (isGluing_comp W₂ W₃)
    (isGluing_comp (W₁.comp W₂) W₃)) (link_eq_of_gluings (isGluing_comp W₁ W₂).1 rfl
      (isGluing_comp W₂ W₃).1 rfl (isGluing_comp (W₁.comp W₂) W₃).1 rfl)

/-- The number of components of the link of a composite is the sum of the two numbers. -/
theorem numComponentsB_comp (W₁ : LinkedBordism M N) (W₂ : LinkedBordism N P) :
    (W₁.comp W₂).link.numComponentsB = W₁.link.numComponentsB + W₂.link.numComponentsB :=
  FramedLink.numComponents_eq_add (isGluing_comp W₁ W₂).1.continuous_left
    (isGluing_comp W₁ W₂).1.continuous_right (isGluing_comp W₁ W₂).1.injective_left
    (isGluing_comp W₁ W₂).1.injective_right
    ((isGluing_comp W₁ W₂).1.disjoint_image_framedLink W₁.link W₂.link) rfl

end Composition

section Cylinder

variable {M N N' N'' : ExtendedSurface}

/-- The identity gives the same parametrisation of the outgoing boundary. -/
theorem reparamOut_refl (W : LinkedBordism M N)
    (h : N.surface.orientation.Preserves N.surface.orientation
      (Diffeomorph.refl (𝓡 2) N.surface.carrier ∞)) :
    W.reparamOut (Diffeomorph.refl (𝓡 2) N.surface.carrier ∞) h = W :=
  rfl

/-- Two parametrisations in turn are that by the composite. -/
theorem reparamOut_reparamOut (W : LinkedBordism M N)
    (f : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hf : N.surface.orientation.Preserves N'.surface.orientation f)
    (g : N'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N''.surface.carrier)
    (hg : N'.surface.orientation.Preserves N''.surface.orientation g) :
    (W.reparamOut f hf).reparamOut g hg =
      W.reparamOut (f.trans g) (hf.diffeomorph_trans hg) :=
  rfl

/-- The point of the outgoing end that is labelled by `y` becomes the one labelled by `g y`, and
the incoming end is kept. -/
theorem reparamOut_ends (W : LinkedBordism M N)
    (g : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hg : N.surface.orientation.Preserves N'.surface.orientation g) (x : M.surface.carrier)
    (y : N.surface.carrier) :
    (W.reparamOut g hg).toBordismB.outEnd (g y) = W.toBordismB.outEnd y ∧
      (W.reparamOut g hg).toBordismB.inEnd x = W.toBordismB.inEnd x :=
  ⟨congrArg (fun z => W.toBordismB.outCollar (Manifold.halfLineMk 0, z)) (g.symm_apply_apply y),
    rfl⟩

/-- **A mapping cylinder composed behind a linked bordism is another parametrisation** of its
outgoing boundary, if the diffeomorphism carries the one Lagrangian subspace to the other. -/
theorem reparamOut_isEquivalent_comp (W : LinkedBordism M N)
    (g : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hg : N.surface.orientation.Preserves N'.surface.orientation g)
    (hL : N'.lagrangian.map (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      N.lagrangian) :
    (W.reparamOut g hg).IsEquivalent (W.comp (mappingCylinder g hg)) := by
  obtain ⟨ε, hε, h⟩ := FurtherNotions.CylinderAction.exists_forall_outCollar_notMem W.link
  obtain ⟨j₁, j₂, hj, hjL⟩ := exists_isGluing_cylinder_of_product (W.toBordismB.relabelOut g hg)
    (L := (W.link : Set W.toBordismB.carrier)) (C := ∅)
    ⟨ε, hε, fun q hq => iff_of_false (h (q.1, g.symm q.2) hq) id⟩
  have hpull : (mappingCylinder g hg).toBordismB.pullLagrangian N'.lagrangian = N.lagrangian :=
    (relabelIn_cylinder_pullLagrangian g hg N'.lagrangian).trans hL
  refine isEquivalent_comp (W₁ := W) (W₂ := mappingCylinder g hg) (j₁ := j₁) (j₂ := j₂)
    ⟨(IsGluing.relabelOut_left_iff g hg).1 hj, _, N.isIntersectionForm_intersectionForm, ?_⟩ ?_
  · show W.weight = W.weight + 0 - _
    rw [hpull, LinearMap.BilinForm.maslovIndex_self_right _
      N.isIntersectionForm_intersectionForm.isAlt]
    ring
  · refine hjL.symm.trans (congrArg (j₁ '' (W.link : Set W.toBordismB.carrier) ∪ ·) ?_)
    exact congrArg (j₂ '' ·) (eq_empty_of_forall_notMem fun _ h => h)

/-- **The cylinder is a unit on the right.** -/
theorem comp_cylinder (W : LinkedBordism M N)
    (h : N.surface.orientation.Preserves N.surface.orientation
      (Diffeomorph.refl (𝓡 2) N.surface.carrier ∞)) :
    (W.comp (mappingCylinder (Diffeomorph.refl (𝓡 2) N.surface.carrier ∞) h)).IsEquivalent W :=
  (W.reparamOut_isEquivalent_comp _ h ((relabelIn_cylinder_pullLagrangian _ h _).symm.trans
    (cylinder_pullLagrangian N.surface N.lagrangian))).symm

/-- **The cylinder is a unit on the left.** -/
theorem cylinder_comp (W : LinkedBordism M N)
    (h : M.surface.orientation.Preserves M.surface.orientation
      (Diffeomorph.refl (𝓡 2) M.surface.carrier ∞)) :
    ((mappingCylinder (Diffeomorph.refl (𝓡 2) M.surface.carrier ∞) h).comp W).IsEquivalent W := by
  obtain ⟨j₁, j₂, hj, hjL⟩ := FurtherNotions.CylinderAction.exists_isGluing_cylinder_keep W.toBordismB
    (FurtherNotions.CylinderAction.exists_forall_inCollar_notMem W.link)
  refine (isEquivalent_comp (W₁ := mappingCylinder _ h) (W₂ := W) (X := W) (j₁ := j₁) (j₂ := j₂)
    ⟨hj, _, M.isIntersectionForm_intersectionForm, ?_⟩ ?_).symm
  · show W.weight = 0 + W.weight - M.intersectionForm.maslovIndexB
      ((cylinder M.surface).pushLagrangian M.lagrangian) _ _
    rw [cylinder_pushLagrangian, LinearMap.BilinForm.maslovIndex_self_left _
      M.isIntersectionForm_intersectionForm.isAlt]
    ring
  · refine Eq.trans ?_ (congrArg (· ∪ j₂ '' (W.link : Set W.toBordismB.carrier))
      (image_empty j₁).symm)
    rw [hjL, empty_union]

/-- **Mapping cylinders compose as diffeomorphisms do**, if the second diffeomorphism carries the
one Lagrangian subspace to the other. -/
theorem mappingCylinder_comp_mappingCylinder
    (f : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hf : M.surface.orientation.Preserves N.surface.orientation f)
    (g : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hg : N.surface.orientation.Preserves N'.surface.orientation g)
    (hL : N'.lagrangian.map (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      N.lagrangian) :
    ((mappingCylinder f hf).comp (mappingCylinder g hg)).IsEquivalent
      (mappingCylinder (f.trans g) (hf.diffeomorph_trans hg)) := by
  have h := isGluing_comp (mappingCylinder f hf) (mappingCylinder g hg)
  refine (isEquivalent_iff_of_link_eq_empty ?_ rfl).2
    ⟨?_, h.toBordism_equiv_mappingCylinder_trans⟩
  · exact (congrArg₂ (· ∪ ·) (image_empty _) (image_empty _)).trans (union_empty _)
  · exact (h.weight_eq_add_of_pullLagrangian_eq
      ((relabelIn_cylinder_pullLagrangian g hg N'.lagrangian).trans hL)).trans (zero_add _)

end Cylinder

section Reverse

variable {M N P : ExtendedSurface}

/-- Reversing twice gives back the linked bordism, up to equivalence. -/
theorem reverse_reverse (W : LinkedBordism M N) : W.reverse.reverse.IsEquivalent W := by
  refine ⟨neg_neg _, Diffeomorph.refl _ _ _, ?_, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, image_id _⟩
  show (- -W.toBordismB.orientation).Preserves W.toBordismB.orientation _
  rw [Manifold.Orientation.neg_neg]
  exact Manifold.Orientation.Preserves.id _

/-- **The reversed composite** is the composite of the reversed pieces in the opposite order. -/
theorem reverse_comp (W₁ : LinkedBordism M N) (W₂ : LinkedBordism N P) :
    (W₁.comp W₂).reverse.IsEquivalent (W₂.reverse.comp W₁.reverse) :=
  isEquivalent_comp (W₁ := W₂.reverse) (W₂ := W₁.reverse) (isGluing_comp W₁ W₂).reverse
    (union_comm _ _)

/-- **The double of a linked bordism has the weight `0`.** -/
theorem weight_comp_reverse (W : LinkedBordism M N) : (W.comp W.reverse).weight = 0 :=
  (isGluing_comp W W.reverse).weight_eq_zero_of_reverse

/-- Reversal respects equivalence. -/
theorem IsEquivalent.reverse {W W' : LinkedBordism M N} (h : W.IsEquivalent W') :
    W.reverse.IsEquivalent W'.reverse := by
  obtain ⟨hw, ψ, ho, hin, hout, hL⟩ := h
  exact ⟨congrArg Neg.neg hw, ψ, fun w => Manifold.Orientation.preservesAt_neg_neg_iff.2 (ho w), hout, hin, hL⟩

end Reverse

section Sum

variable {M N P M' N' P' : ExtendedSurface}

/-- The number of components of the link of a disjoint union is the sum of the two numbers. -/
theorem numComponentsB_sum (W : LinkedBordism M N) (W' : LinkedBordism M' N') :
    (W.sum W').link.numComponentsB = W.link.numComponentsB + W'.link.numComponentsB :=
  FramedLink.numComponents_eq_add continuous_inl continuous_inr Sum.inl_injective
    Sum.inr_injective disjoint_image_inl_image_inr rfl

/-- The images of the four links in a disjoint union of two gluings, grouped by the gluings and by
the pieces. -/
private theorem link_sum_eq {A B C A' B' C' : Type} (f : A → C) (g : B → C) (f' : A' → C')
    (g' : B' → C') {K : Set A} {L : Set B} {K' : Set A'} {L' : Set B'} :
    Sum.inl '' (f '' K ∪ g '' L) ∪ Sum.inr '' (f' '' K' ∪ g' '' L') =
      Sum.map f f' '' (Sum.inl '' K ∪ Sum.inr '' K') ∪
        Sum.map g g' '' (Sum.inl '' L ∪ Sum.inr '' L') := by
  simp only [image_union, image_image, Sum.map_inl, Sum.map_inr]
  exact union_union_union_comm _ _ _ _

/-- **Disjoint unions of composites**: composing piece by piece gives the disjoint union of the
two composites. -/
theorem sum_comp_sum (W₁ : LinkedBordism M N) (W₂ : LinkedBordism N P) (W₁' : LinkedBordism M' N')
    (W₂' : LinkedBordism N' P') :
    ((W₁.comp W₂).sum (W₁'.comp W₂')).IsEquivalent ((W₁.sum W₁').comp (W₂.sum W₂')) := by
  have hN : Module.Finite ℝ (AlgebraicTopology.singularCohomologyB ℝ N.surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have hN' : Module.Finite ℝ (AlgebraicTopology.singularCohomologyB ℝ N'.surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  exact isEquivalent_comp ((isGluing_comp W₁ W₂).sum (isGluing_comp W₁' W₂')) (link_sum_eq _ _ _ _)

end Sum

section Underlying

variable {M N M' N' : ExtendedSurface}

/-- **The oriented bordism of a mapping cylinder** is equivalent to the mapping cylinder of oriented
bordisms, where the outgoing end is the one that is read through the diffeomorphism. -/
theorem mappingCylinder_toBordismB_equiv
    (f : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hf : M.surface.orientation.Preserves N.surface.orientation f) :
    (mappingCylinder f hf).toBordismB.Equiv (Bordism.mappingCylinder f hf) :=
  (ofDiffeo_equiv_relabelIn_cylinder f hf).symm

/-- The oriented bordism of a linked bordism with another parametrisation. -/
theorem toBordismB_reparamOut (W : LinkedBordism M N)
    (g : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hg : N.surface.orientation.Preserves N'.surface.orientation g) :
    (W.reparamOut g hg).toBordismB = Bordism.reparamOut W.toBordismB g hg :=
  rfl

/-- The oriented bordism of a disjoint union. -/
theorem toBordismB_sum (W : LinkedBordism M N) (W' : LinkedBordism M' N') :
    (W.sum W').toBordismB = Bordism.disjointUnion W.toBordismB W'.toBordismB :=
  rfl

/-- The oriented bordism of a reversed linked bordism. -/
theorem toBordismB_reverse (W : LinkedBordism M N) : W.reverse.toBordismB = W.toBordismB.reverse :=
  rfl

end Underlying

section Examples

/-- The 3-sphere with the weight `n` and the framed link `L`, a closed linked bordism. -/
noncomputable abbrev linkedSphere (n : ℤ)
    (L : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) :
    LinkedBordism ExtendedSurface.empty ExtendedSurface.empty :=
  ⟨extendedSphere n, L⟩

/-- The 3-sphere contains a framed link with one component. -/
theorem exists_numComponentsB_eq_one :
    ∃ L : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier, L.numComponentsB = 1 :=
  haveI : BoundarylessManifold (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)))
  FramedLink.exists_numComponents_eq_one (BordismB.sphere 2).orientation finrank_euclideanSpace_fin
    (x := (nonempty_sphere_carrier 2).some) BoundarylessManifold.isInteriorPoint

/-- 3-spheres with different weights are not equivalent, whatever the links. -/
theorem not_isEquivalent_of_weight_ne {n n' : ℤ} (h : n ≠ n')
    (L L' : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) :
    ¬ (linkedSphere n L).IsEquivalent (linkedSphere n' L') := fun h' => h h'.1

/-- **The link counts**: some 3-sphere with a link is not equivalent to the 3-sphere of the same
weight with the empty link. -/
theorem exists_not_isEquivalent_empty (n : ℤ) :
    ∃ L, ¬ (linkedSphere n L).IsEquivalent (linkedSphere n ∅) := by
  obtain ⟨L, hL⟩ := exists_numComponentsB_eq_one
  refine ⟨L, fun h => ?_⟩
  have h1 : L.numComponentsB = (∅ : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier).numComponentsB :=
    h.numComponentsB_eq
  rw [hL, FramedLink.numComponents_empty] at h1
  exact one_ne_zero h1

/-- **The weights of composites along the empty surface add up.** -/
theorem weight_comp_linkedSphere (n n' : ℤ)
    (L L' : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) :
    ((linkedSphere n L).comp (linkedSphere n' L')).weight = n + n' :=
  (isGluing_comp _ _).weight_eq_add_of_isEmpty

open ClosedOrientedManifold in
/-- **The diffeomorphism of a mapping cylinder counts**: the mapping cylinder of the exchange of two
2-spheres is not equivalent to the cylinder over them. -/
theorem not_isEquivalent_mappingCylinder_sumComm :
    ¬ (mappingCylinder (M := extendedTwoSphere.sum extendedTwoSphere)
        (N := extendedTwoSphere.sum extendedTwoSphere)
        (sumComm (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.sphere 2))
        (preserves_sumComm (ClosedOrientedManifold.sphere 2)
          (ClosedOrientedManifold.sphere 2))).IsEquivalent
      (mappingCylinder (M := extendedTwoSphere.sum extendedTwoSphere)
        (N := extendedTwoSphere.sum extendedTwoSphere)
        (Diffeomorph.refl (𝓡 2) (extendedTwoSphere.sum extendedTwoSphere).surface.carrier ∞)
        (Manifold.Orientation.Preserves.id _)) := fun h =>
  not_equiv_cylinder_mappingCylinder_sumComm_extendedTwoSphere
    ((isEquivalent_iff_of_link_eq_empty rfl rfl).1 h).2

/-- The cylinder over the torus from the line of the class `u` to the line of the class `v`. -/
noncomputable abbrev torusCylinder
    (u v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hu : u ≠ 0)
    (hv : v ≠ 0) : LinkedBordism (extendedTorus u hu) (extendedTorus v hv) :=
  mappingCylinder (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞)
    (Manifold.Orientation.Preserves.id _)

open Manifold.FlatTorus in
/-- **A composite whose weight is corrected.**  On the torus, between the lines of the first winding
class, of the second and of their sum, two cylinders of weight `0` have a composite of weight
`1`. -/
theorem weight_comp_torusCylinder :
    ((torusCylinder (windingClassOne ℝ) (windingClassTwo ℝ) (windingClassOne_ne_zero ℝ)
      (windingClassTwo_ne_zero ℝ)).comp (torusCylinder (windingClassTwo ℝ)
        (windingClassOne ℝ + windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)
        windingClassOne_add_windingClassTwo_ne_zero)).weight = 1 :=
  (ExtendedBordismB.IsGluing.weight_eq_one_of_cylinder_flatTorus (isGluing_comp
    (torusCylinder (windingClassOne ℝ) (windingClassTwo ℝ) (windingClassOne_ne_zero ℝ)
      (windingClassTwo_ne_zero ℝ)) (torusCylinder (windingClassTwo ℝ)
        (windingClassOne ℝ + windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)
        windingClassOne_add_windingClassTwo_ne_zero))).1

end Examples

end Published2.LinkedBordism
