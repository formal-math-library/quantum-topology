import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong

/-!
# Values multiply

A composite of two closed decorated cobordisms is the two side by side: the components of both are
its components and the weights add up. So its value is the product of the two values, when the
invariant of connected triples is invariant under diffeomorphisms.

## Main results

* `Canon.DecoratedCobordism.IsZValue.mul_of_isComposite`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- A closed decorated manifold has no boundary. -/
private lemma isInteriorPoint_closed
    (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) (x : C.Carrier) :
    (collarModel 2).IsInteriorPoint x := by
  refine not_not.1 fun hx ↦ ?_
  have hb : x ∈ (collarModel 2).boundary C.Carrier :=
    ((collarModel 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  rcases C.bordism.boundary_eq.subset hb with ⟨⟨a, t⟩, -, -⟩ | ⟨⟨a, t⟩, -, -⟩ <;>
    exact isEmptyElim a

/-- A union over two finite families one after the other. -/
private lemma iUnion_append {α : Type*} {β : Type*} {n n' : ℕ} {f : Fin n → β} {g : Fin n' → β}
    {A : β → Set α} : ⋃ i, A (Fin.append f g i) = (⋃ a, A (f a)) ∪ ⋃ b, A (g b) := by
  ext q
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left a => rw [Fin.append_left] at hi; exact Or.inl ⟨a, hi⟩
    | right b => rw [Fin.append_right] at hi; exact Or.inr ⟨b, hi⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨Fin.castAdd n' a, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n b, by rwa [Fin.append_right]⟩

/-- An injective endomorphism of the model space is surjective. -/
private lemma surjective_of_injective_model
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)} (hf : Injective f) : Surjective f :=
  (LinearMap.injective_iff_surjective (f := f.toLinearMap)).1 hf

/-- Two closed decorated manifolds carried into a third, side by side and onto it, with their
graphs and classes, give their components as its components. -/
private theorem exists_isComponentDecomposition_append
    {C₁ C₂ C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {j₁ : C₁.Carrier → C.Carrier} {j₂ : C₂.Carrier → C.Carrier}
    (e₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₁ ∧ Injective j₁ ∧
      (∀ x, Injective (differential (collarModel 2) (collarModel 2) j₁ x)) ∧
      IsOrientationPreserving C₁.bordism.orientation C.bordism.orientation j₁)
    (e₂ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₂ ∧ Injective j₂ ∧
      (∀ x, Injective (differential (collarModel 2) (collarModel 2) j₂ x)) ∧
      IsOrientationPreserving C₂.bordism.orientation C.bordism.orientation j₂)
    (hu : range j₁ ∪ range j₂ = univ) (hd : Disjoint (range j₁) (range j₂))
    (himg : C.graph.image = j₁ '' C₁.graph.image ∪ j₂ '' C₂.graph.image)
    (hcp : C.graph.couponsAlong id = C₁.graph.couponsAlong j₁ ∪ C₂.graph.couponsAlong j₂)
    (hst : C.graph.strandsAlong (collarModel 2) id univ =
      C₁.graph.strandsAlong (collarModel 2) j₁ univ ∪ C₂.graph.strandsAlong (collarModel 2) j₂ univ)
    {f₁ : C(C₁.Complement, C.Complement)} {f₂ : C(C₂.Complement, C.Complement)}
    (hf₁ : ∀ p, (f₁ p : C.Carrier) = j₁ p.1) (hf₂ : ∀ p, (f₂ p : C.Carrier) = j₂ p.1)
    (hω₁ : ∀ z, RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 f₁ z) =
      RelativeCohomologyOne.toHomologyHom C₁.omega z)
    (hω₂ : ∀ z, RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 f₂ z) =
      RelativeCohomologyOne.toHomologyHom C₂.omega z)
    {n n' : ℕ} {Y : Fin n → ColouredTriple r} {ι : ∀ i, (Y i).manifold.carrier → C₁.Carrier}
    {Y' : Fin n' → ColouredTriple r} {ι' : ∀ i, (Y' i).manifold.carrier → C₂.Carrier}
    (h : C₁.IsComponentDecomposition Y ι) (h' : C₂.IsComponentDecomposition Y' ι') :
    ∃ κ : ∀ i, (Fin.append Y Y' i).manifold.carrier → C.Carrier,
      C.IsComponentDecomposition (Fin.append Y Y') κ := by
  classical
  let P : Fin (n + n') → Σ X : ColouredTriple r, X.manifold.carrier → C.Carrier :=
    Fin.append (fun i ↦ ⟨Y i, j₁ ∘ ι i⟩) (fun i ↦ ⟨Y' i, j₂ ∘ ι' i⟩)
  have hPY : Fin.append Y Y' = fun i ↦ (P i).1 := funext fun i ↦
    Fin.addCases (fun a ↦ by simp only [P, Fin.append_left])
      (fun b ↦ by simp only [P, Fin.append_right]) i
  rw [hPY]
  refine ⟨fun i ↦ (P i).2, ?_⟩
  have hall : ∀ {Q : (Σ X : ColouredTriple r, X.manifold.carrier → C.Carrier) → Prop},
      (∀ a, Q ⟨Y a, j₁ ∘ ι a⟩) → (∀ b, Q ⟨Y' b, j₂ ∘ ι' b⟩) → ∀ i, Q (P i) := fun hl hr i ↦
    Fin.addCases (fun a ↦ by simpa [P] using hl a) (fun b ↦ by simpa [P] using hr b) i
  have hl₁ : ∀ x, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j₁ x := fun x ↦
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image (isInteriorPoint_closed C₁ x)
      (isInteriorPoint_closed C _) Filter.univ_mem e₁.1.contMDiffOn
      ⟨e₁.2.2.1 x, surjective_of_injective_model (e₁.2.2.1 x)⟩
  have hl₂ : ∀ x, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j₂ x := fun x ↦
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image (isInteriorPoint_closed C₂ x)
      (isInteriorPoint_closed C _) Filter.univ_mem e₂.1.contMDiffOn
      ⟨e₂.2.2.1 x, surjective_of_injective_model (e₂.2.2.1 x)⟩
  refine ⟨hall (Q := fun q ↦ ConnectedSpace q.1.manifold.carrier) h.connectedSpace
      h'.connectedSpace,
    hall (Q := fun q ↦ IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ q.2)
      (fun a x ↦ (h.isLocalDiffeomorph a x).comp (hg := hl₁ _))
      (fun b x ↦ (h'.isLocalDiffeomorph b x).comp (hg := hl₂ _)),
    hall (Q := fun q ↦ IsOrientationPreserving q.1.manifold.orientation C.bordism.orientation q.2)
      (fun a ↦ e₁.2.2.2.comp (h.isOrientationPreserving a) (e₁.1.mdifferentiable (by simp))
        ((h.isLocalDiffeomorph a).contMDiff.mdifferentiable (by simp)))
      (fun b ↦ e₂.2.2.2.comp (h'.isOrientationPreserving b) (e₂.1.mdifferentiable (by simp))
        ((h'.isLocalDiffeomorph b).contMDiff.mdifferentiable (by simp))),
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hinj : ∀ i, Injective (P i).2 := hall (Q := fun q ↦ Injective q.2)
      (fun a ↦ e₁.2.1.comp (h.injective a))
      (fun b ↦ e₂.2.1.comp (h'.injective b))
    have hidx : ∀ i k, ¬ Disjoint (range (P i).2) (range (P k).2) → i = k := by
      intro i k hik
      induction i using Fin.addCases with
      | left a =>
        induction k using Fin.addCases with
        | left a' =>
          simp only [P] at hik
          rw [Fin.append_left, Fin.append_left] at hik
          obtain ⟨_, ⟨x, rfl⟩, y, hy⟩ := Set.not_disjoint_iff.1 hik
          exact congrArg _ (h.eq_of_apply_eq (e₁.2.1 hy.symm))
        | right b =>
          simp only [P] at hik
          rw [Fin.append_left, Fin.append_right] at hik
          exact absurd (hd.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)) hik
      | right b =>
        induction k using Fin.addCases with
        | left a =>
          simp only [P] at hik
          rw [Fin.append_left, Fin.append_right] at hik
          exact absurd
            (hd.symm.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)) hik
        | right b' =>
          simp only [P] at hik
          rw [Fin.append_right, Fin.append_right] at hik
          obtain ⟨_, ⟨x, rfl⟩, y, hy⟩ := Set.not_disjoint_iff.1 hik
          exact congrArg _ (h'.eq_of_apply_eq (e₂.2.1 hy.symm))
    rintro ⟨i, x⟩ ⟨k, y⟩ he
    obtain rfl := hidx i k (Set.not_disjoint_iff.2 ⟨_, ⟨x, rfl⟩, y, he.symm⟩)
    exact congrArg (Sigma.mk i) (hinj i he)
  · intro p
    have : p ∈ ⋃ i, range (P i).2 := by
      refine iUnion_append (A := fun q : Σ X : ColouredTriple r, X.manifold.carrier → C.Carrier ↦
        range q.2) |>.ge ?_
      rcases hu.ge (mem_univ p) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain ⟨a, y, rfl⟩ := h.exists_apply_eq x
        exact Or.inl (mem_iUnion.2 ⟨a, y, rfl⟩)
      · obtain ⟨b, y, rfl⟩ := h'.exists_apply_eq x
        exact Or.inr (mem_iUnion.2 ⟨b, y, rfl⟩)
    obtain ⟨i, x, hx⟩ := mem_iUnion.1 this
    exact ⟨⟨i, x⟩, hx⟩
  · refine Eq.trans ?_ (iUnion_append (A := fun q : Σ X : ColouredTriple r,
      X.manifold.carrier → C.Carrier ↦ q.2 '' q.1.graph.image)).symm
    rw [himg, h.2.2.2.2.1, h'.2.2.2.2.1, image_iUnion,
      image_iUnion]
    simp only [← image_comp]
  · refine Eq.trans ?_ (iUnion_append (A := fun q : Σ X : ColouredTriple r,
      X.manifold.carrier → C.Carrier ↦ q.1.graph.couponsAlong q.2)).symm
    rw [hcp, ← comp_id j₁, ← comp_id j₂,
      EmbeddedRibbonGraph.couponsAlong_comp, EmbeddedRibbonGraph.couponsAlong_comp,
      h.2.2.2.2.2.1, h'.2.2.2.2.2.1, image_iUnion, image_iUnion]
    simp only [comp_id, EmbeddedRibbonGraph.couponsAlong_comp]
  · refine Eq.trans ?_ (iUnion_append (A := fun q : Σ X : ColouredTriple r,
      X.manifold.carrier → C.Carrier ↦ q.1.graph.strandsAlong (collarModel 2) q.2 univ)).symm
    rw [hst, ← comp_id j₁, ← comp_id j₂,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image fun _ _ _ _ ↦
        ⟨mdifferentiableAt_id, e₁.1.mdifferentiableAt (by simp)⟩,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image fun _ _ _ _ ↦
        ⟨mdifferentiableAt_id, e₂.1.mdifferentiableAt (by simp)⟩,
      h.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.1, image_iUnion, image_iUnion, comp_id, comp_id]
    refine congrArg₂ _ (iUnion_congr fun a ↦ ?_) (iUnion_congr fun b ↦ ?_)
    · exact (EmbeddedRibbonGraph.strandsAlong_comp_eq_image fun _ _ _ _ ↦
        ⟨(h.isLocalDiffeomorph a).contMDiff.mdifferentiableAt (by simp),
          e₁.1.mdifferentiableAt (by simp)⟩).symm
    · exact (EmbeddedRibbonGraph.strandsAlong_comp_eq_image fun _ _ _ _ ↦
        ⟨(h'.isLocalDiffeomorph b).contMDiff.mdifferentiableAt (by simp),
          e₂.1.mdifferentiableAt (by simp)⟩).symm
  · refine hall (Q := fun q : Σ X : ColouredTriple r, X.manifold.carrier → C.Carrier ↦
      ∃ j : C(↥q.1.graph.imageᶜ, C.Complement), (∀ p, (j p : C.Carrier) = q.2 p) ∧
        ∀ z, q.1.omega z = RelativeCohomologyOne.toHomologyHom C.omega
          (singularHomologyMap 1 j z)) (fun a ↦ ?_) (fun b ↦ ?_)
    · obtain ⟨j, hj, hjω⟩ := h.2.2.2.2.2.2.2 a
      exact ⟨f₁.comp j, fun p ↦ (hf₁ _).trans (congrArg j₁ (hj p)), fun z ↦ by
        rw [hjω z, singularHomologyMap_comp]; exact (hω₁ _).symm⟩
    · obtain ⟨j, hj, hjω⟩ := h'.2.2.2.2.2.2.2 b
      exact ⟨f₂.comp j, fun p ↦ (hf₂ _).trans (congrArg j₂ (hj p)), fun z ↦ by
        rw [hjω z, singularHomologyMap_comp]; exact (hω₂ _).symm⟩

variable
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)

include hI in
/-- The value of a composite of closed decorated cobordisms is the product of their values. -/
theorem IsZValue.mul_of_isComposite
    {C D K : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)} {a b : ℂ}
    (ha : C.IsZValue a) (hb : D.IsZValue b) (hK : IsComposite C D K) : K.IsZValue (a * b) := by
  obtain ⟨N₁, N₂, N, hd₁, hd₂, hdK, hw, j₁, j₂, e₁, e₂, hu, hi, -, -, -, himg, hcp, hst, c,
    ⟨f₁, h₁, p₁, c₁⟩, ⟨f₂, h₂, p₂, c₂⟩, c₃⟩ := hK
  obtain ⟨n, Y, ι, x, h, hx, rfl⟩ := ha.of_isDiffeomorphic hI hd₁
  obtain ⟨n', Y', ι', x', h', hx', rfl⟩ := hb.of_isDiffeomorphic hI hd₂
  refine IsZValue.of_isDiffeomorphic hI hdK.symm ?_
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hd : Disjoint (range j₁) (range j₂) := disjoint_iff_inter_eq_empty.2 (hi.trans (by
    rw [image_eq_empty]
    exact range_eq_empty _))
  have key : ∀ {Z : Type} [TopologicalSpace Z] (f : C(Z, N.Complement)) (z),
      RelativeCohomologyOne.toHomologyHom N.omega (singularHomologyMap 1 f z) =
        RelativeCohomologyOne.toHomologyHom c (singularHomologyMap 1 f z) := fun f z ↦
    (congrArg (RelativeCohomologyOne.toHomologyHom · _) c₃.symm).trans
      ((RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
        (congrArg _ (singularHomologyMap_id _)))
  obtain ⟨κ, hκ⟩ := exists_isComponentDecomposition_append e₁ e₂ hu hd himg hcp hst p₁ p₂
    (fun z ↦ (key f₁ z).trans ((RelativeCohomologyOne.toHomologyHom_map f₁ h₁ c z).symm.trans
      (congrArg (RelativeCohomologyOne.toHomologyHom · z) c₁)))
    (fun z ↦ (key f₂ z).trans ((RelativeCohomologyOne.toHomologyHom_map f₂ h₂ c z).symm.trans
      (congrArg (RelativeCohomologyOne.toHomologyHom · z) c₂))) h h'
  refine ⟨n + n', _, κ, Fin.append x x', hκ, fun i ↦ ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact hx i
    | right i => rw [Fin.append_right, Fin.append_right]; exact hx' i
  · have hm : N.weight = N₁.weight + N₂.weight := by
      have : Subsingleton (RealFirstCohomology (DecoratedSurface.empty r).surface.carrier) :=
        inferInstance
      rw [hw, Subsingleton.elim (N₁.bordism.pushLagrangian (DecoratedSurface.empty r).lagrangian)
        (DecoratedSurface.empty r).lagrangian, maslovIndex_self, sub_zero]
      exact fun u ↦ by rw [Subsingleton.elim u 0, map_zero]
    have hδ : cgpDelta r ≠ 0 := mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)
    have hs : ∀ f : ColouredTriple r → ℕ,
        ∑ i, f (Fin.append Y Y' i) = (∑ a, f (Y a)) + ∑ b, f (Y' b) := fun f ↦ by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [hm, zpow_add₀ hδ, hs fun q ↦ (bettiNumber ℚ 1 q.manifold.carrier).toNat]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, pow_add]
    ring

end Canon.DecoratedCobordism

end
