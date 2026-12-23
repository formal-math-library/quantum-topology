import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Sum
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.UnitIso
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalAssoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.MappingCylinderComp

/-!
# Disjoint union, units and reassociation

The identity cylinder of a disjoint union is the disjoint union of the identity cylinders. Along
this and along the identification of composites of disjoint unions, disjoint union carries the
unit and reassociation diffeomorphisms to those of disjoint unions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Manifold

section Absorb

variable {Y Y' W W' Z Z' : Type*} {c : Y × EuclideanHalfSpace 1 → W}
  {c' : Y' × EuclideanHalfSpace 1 → W'} {j : W → Z} {j' : W' → Z'} {σ : Y × ℝ → Z}
  {σ' : Y' × ℝ → Z'} {k : Y × Icc (0 : ℝ) 1 → Z} {k' : Y' × Icc (0 : ℝ) 1 → Z'}

/-- Absorption is natural in maps which respect the collars and the pieces. -/
theorem absorbMap_map (hc : Injective c) (hc' : Injective c') {g : Y → Y'} {i : W → W'}
    {F : Z → Z'} (hj : ∀ w, F (j w) = j' (i w)) (hσ : ∀ y r, F (σ (y, r)) = σ' (g y, r))
    (hk : ∀ y u, F (k (y, u)) = k' (g y, u)) (hi : ∀ y s, i (c (y, s)) = c' (g y, s))
    (hr : ∀ w, i w ∈ range c' → w ∈ range c) (w : W) :
    F (absorbMap c j σ k w) = absorbMap c' j' σ' k' (i w) := by
  by_cases h : w ∈ range c
  · obtain ⟨⟨y, s⟩, rfl⟩ := h
    rw [hi, absorbMap, hc.extend_apply, absorbMap, hc'.extend_apply]
    unfold absorbCollar
    split_ifs
    exacts [hσ y _, hk y _]
  · rw [absorbMap, absorbMap, extend_apply' _ _ _ h, extend_apply' _ _ _ fun h' ↦ h (hr w h'), hj]

end Absorb

/-- A map of glued manifolds over maps of the pieces which respect the collars respects the
seams. -/
theorem CollarGluing.map_seam {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ E' H'} {Y Y' : Type*}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y] [TopologicalSpace Y']
    [ChartedSpace H' Y'] [IsManifold J' ∞ Y'] {A B A' B' : Type*} [TopologicalSpace A]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) A] [IsManifold (J.prod (𝓡∂ 1)) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) B]
    [IsManifold (J.prod (𝓡∂ 1)) ∞ B] [TopologicalSpace A']
    [ChartedSpace (ModelProd H' (EuclideanHalfSpace 1)) A'] [IsManifold (J'.prod (𝓡∂ 1)) ∞ A']
    [TopologicalSpace B'] [ChartedSpace (ModelProd H' (EuclideanHalfSpace 1)) B']
    [IsManifold (J'.prod (𝓡∂ 1)) ∞ B'] {G : CollarGluing J Y A B}
    {G' : CollarGluing J' Y' A' B'} {F : G.Space → G'.Space} {g : Y → Y'} {i : A → A'}
    {j : B → B'} (hl : ∀ a, F (G.inl a) = G'.inl (i a)) (hr : ∀ b, F (G.inr b) = G'.inr (j b))
    (h₁ : ∀ y s, i (G.collar₁ (y, s)) = G'.collar₁ (g y, s))
    (h₂ : ∀ y s, j (G.collar₂ (y, s)) = G'.collar₂ (g y, s)) (y : Y) (r : ℝ) :
    F (G.seam (y, r)) = G'.seam (g y, r) := by
  rcases le_total r 0 with h | h
  · rw [G.seam_of_nonpos (p := (y, r)) h, hl, h₁, G'.seam_of_nonpos (p := (g y, r)) h]
  · rw [G.seam_of_nonneg (p := (y, r)) h, hr, h₂, G'.seam_of_nonneg (p := (g y, r)) h]

end Canon.Manifold

namespace Canon.Bordism.Iso

open Canon.Manifold

variable {d : ℕ} {X Y Z U X' Y' Z' U' : ClosedOrientedManifold d}

/-- The identity cylinder of a disjoint union is the disjoint union of the identity cylinders. -/
def idCylinderSum (X X' : ClosedOrientedManifold d) :
    Iso (X.disjointUnion X').idCylinder (X.idCylinder.sum X'.idCylinder) where
  toDiffeomorph := CornerBordism.sumCylinder X X'
  isOrientationPreserving := CornerBordism.isOrientationPreserving_sumCylinder X X'
  inCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)
  outCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)

theorem idCylinderSum_symm_inl (X X' : ClosedOrientedManifold d) (x : X.carrier)
    (u : Icc (0 : ℝ) 1) :
    (idCylinderSum X X').symm.toDiffeomorph (Sum.inl (x, u)) = (Sum.inl x, u) :=
  (idCylinderSum X X').toDiffeomorph.symm_apply_eq.2 rfl

theorem idCylinderSum_symm_inr (X X' : ClosedOrientedManifold d) (x : X'.carrier)
    (u : Icc (0 : ℝ) 1) :
    (idCylinderSum X X').symm.toDiffeomorph (Sum.inr (x, u)) = (Sum.inr x, u) :=
  (idCylinderSum X X').toDiffeomorph.symm_apply_eq.2 rfl

/-- The left units of two bordisms, side by side, are the left unit of their disjoint union. -/
theorem sum_leftUnit (A : Bordism X Y) (B : Bordism X' Y') :
    (leftUnit A).sum (leftUnit B) =
      ((sumCompSum X.idCylinder A X'.idCylinder B).trans
        ((idCylinderSum X X').symm.comp (refl (A.sum B)))).trans (leftUnit (A.sum B)) := by
  refine Iso.ext fun z ↦ ?_
  set G := (X.disjointUnion X').idCylinder.gluing (A.sum B)
  set T := (sumCompSum X.idCylinder A X'.idCylinder B).trans
    ((idCylinderSum X X').symm.comp (refl (A.sum B)))
  have hC := isCylinderGluing_left (A.sum B)
  rcases (z : (X.idCylinder.comp A).carrier ⊕ (X'.idCylinder.comp B).carrier) with q | q
  · obtain ⟨w, rfl⟩ := (leftUnit A).toDiffeomorph.symm.surjective q
    refine (congrArg Sum.inl ((leftUnit A).toDiffeomorph.apply_symm_apply w)).trans
      ((leftUnit (A.sum B)).toDiffeomorph.eq_symm_apply.1 ?_).symm
    refine absorbMap_map (F := fun p ↦ T.toDiffeomorph (Sum.inl p)) (i := Sum.inl) (g := Sum.inl)
      (isCylinderGluing_left A).collar_injective hC.collar_injective (fun _ ↦ rfl) (fun y r ↦ ?_)
      (fun y u ↦ ?_) (fun _ _ ↦ rfl) ?_ w
    · exact CollarGluing.map_seam (G' := G) (F := fun p ↦ T.toDiffeomorph (Sum.inl p))
        (j := Sum.inl) (i := fun a ↦ ((Sum.inl a.1 : X.carrier ⊕ X'.carrier), a.2))
        (fun a ↦ congrArg G.inl (idCylinderSum_symm_inl X X' a.1 a.2)) (fun _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) y (-r)
    · exact congrArg G.inl (idCylinderSum_symm_inl X X' y _)
    · rintro v ⟨⟨x | x, t⟩, h⟩
      exacts [⟨(x, t), Sum.inl_injective h⟩, absurd h Sum.inr_ne_inl]
  · obtain ⟨w, rfl⟩ := (leftUnit B).toDiffeomorph.symm.surjective q
    refine (congrArg Sum.inr ((leftUnit B).toDiffeomorph.apply_symm_apply w)).trans
      ((leftUnit (A.sum B)).toDiffeomorph.eq_symm_apply.1 ?_).symm
    refine absorbMap_map (F := fun p ↦ T.toDiffeomorph (Sum.inr p)) (i := Sum.inr) (g := Sum.inr)
      (isCylinderGluing_left B).collar_injective hC.collar_injective (fun _ ↦ rfl) (fun y r ↦ ?_)
      (fun y u ↦ ?_) (fun _ _ ↦ rfl) ?_ w
    · exact CollarGluing.map_seam (G' := G) (F := fun p ↦ T.toDiffeomorph (Sum.inr p))
        (j := Sum.inr) (i := fun a ↦ ((Sum.inr a.1 : X.carrier ⊕ X'.carrier), a.2))
        (fun a ↦ congrArg G.inl (idCylinderSum_symm_inr X X' a.1 a.2)) (fun _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) y (-r)
    · exact congrArg G.inl (idCylinderSum_symm_inr X X' y _)
    · rintro v ⟨⟨x | x, t⟩, h⟩
      exacts [absurd h Sum.inl_ne_inr, ⟨(x, t), Sum.inr_injective h⟩]

/-- The right units of two bordisms, side by side, are the right unit of their disjoint union. -/
theorem sum_rightUnit (A : Bordism X Y) (B : Bordism X' Y') :
    (rightUnit A).sum (rightUnit B) =
      ((sumCompSum A Y.idCylinder B Y'.idCylinder).trans
        ((refl (A.sum B)).comp (idCylinderSum Y Y').symm)).trans (rightUnit (A.sum B)) := by
  refine Iso.ext fun z ↦ ?_
  set G := (A.sum B).gluing (Y.disjointUnion Y').idCylinder
  set T := (sumCompSum A Y.idCylinder B Y'.idCylinder).trans
    ((refl (A.sum B)).comp (idCylinderSum Y Y').symm)
  have hC := isCylinderGluing_right (A.sum B)
  rcases (z : (A.comp Y.idCylinder).carrier ⊕ (B.comp Y'.idCylinder).carrier) with q | q
  · obtain ⟨w, rfl⟩ := (rightUnit A).toDiffeomorph.symm.surjective q
    refine (congrArg Sum.inl ((rightUnit A).toDiffeomorph.apply_symm_apply w)).trans
      ((rightUnit (A.sum B)).toDiffeomorph.eq_symm_apply.1 ?_).symm
    refine absorbMap_map (F := fun p ↦ T.toDiffeomorph (Sum.inl p)) (i := Sum.inl) (g := Sum.inl)
      (isCylinderGluing_right A).collar_injective hC.collar_injective (fun _ ↦ rfl) (fun y r ↦ ?_)
      (fun y u ↦ ?_) (fun _ _ ↦ rfl) ?_ w
    · exact CollarGluing.map_seam (G' := G) (F := fun p ↦ T.toDiffeomorph (Sum.inl p))
        (i := Sum.inl) (j := fun a ↦ ((Sum.inl a.1 : Y.carrier ⊕ Y'.carrier), a.2))
        (fun _ ↦ rfl) (fun a ↦ congrArg G.inr (idCylinderSum_symm_inl Y Y' a.1 a.2))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) y r
    · exact congrArg G.inr (idCylinderSum_symm_inl Y Y' y _)
    · rintro v ⟨⟨x | x, t⟩, h⟩
      exacts [⟨(x, t), Sum.inl_injective h⟩, absurd h Sum.inr_ne_inl]
  · obtain ⟨w, rfl⟩ := (rightUnit B).toDiffeomorph.symm.surjective q
    refine (congrArg Sum.inr ((rightUnit B).toDiffeomorph.apply_symm_apply w)).trans
      ((rightUnit (A.sum B)).toDiffeomorph.eq_symm_apply.1 ?_).symm
    refine absorbMap_map (F := fun p ↦ T.toDiffeomorph (Sum.inr p)) (i := Sum.inr) (g := Sum.inr)
      (isCylinderGluing_right B).collar_injective hC.collar_injective (fun _ ↦ rfl) (fun y r ↦ ?_)
      (fun y u ↦ ?_) (fun _ _ ↦ rfl) ?_ w
    · exact CollarGluing.map_seam (G' := G) (F := fun p ↦ T.toDiffeomorph (Sum.inr p))
        (i := Sum.inr) (j := fun a ↦ ((Sum.inr a.1 : Y.carrier ⊕ Y'.carrier), a.2))
        (fun _ ↦ rfl) (fun a ↦ congrArg G.inr (idCylinderSum_symm_inr Y Y' a.1 a.2))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) y r
    · exact congrArg G.inr (idCylinderSum_symm_inr Y Y' y _)
    · rintro v ⟨⟨x | x, t⟩, h⟩
      exacts [absurd h Sum.inl_ne_inr, ⟨(x, t), Sum.inr_injective h⟩]

/-- Disjoint union carries reassociations to reassociations. -/
theorem sum_assoc_comp (f : Bordism X Y) (g : Bordism Y Z) (h : Bordism Z U)
    (f' : Bordism X' Y') (g' : Bordism Y' Z') (h' : Bordism Z' U') :
    ((assoc f g h).sum (assoc f' g' h')).trans
        ((sumCompSum f (g.comp h) f' (g'.comp h')).trans
          ((refl (f.sum f')).comp (sumCompSum g h g' h'))) =
      ((sumCompSum (f.comp g) h (f'.comp g') h').trans
        ((sumCompSum f g f' g').comp (refl (h.sum h')))).trans
          (assoc (f.sum f') (g.sum g') (h.sum h')) := by
  refine Iso.ext fun z ↦ ?_
  rcases (z : ((f.comp g).comp h).carrier ⊕ ((f'.comp g').comp h').carrier) with q | q
  · rcases ((f.comp g).gluing h).exists_inl_or_inr q with ⟨r, rfl⟩ | ⟨w, rfl⟩
    · rcases (f.gluing g).exists_inl_or_inr r with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rfl
  · rcases ((f'.comp g').gluing h').exists_inl_or_inr q with ⟨r, rfl⟩ | ⟨w, rfl⟩
    · rcases (f'.gluing g').exists_inl_or_inr r with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rfl

end Canon.Bordism.Iso

end
