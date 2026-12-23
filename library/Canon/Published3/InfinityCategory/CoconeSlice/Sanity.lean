/-
Tests for the cocones under a diagram.
-/
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Published3.InfinityCategory.CoconeSlice

/-!
# Tests for `Published3.CoconeSlice`

* The objects of the slice under `p` with cone point `x` are the natural transformations from `p` to
  the constant diagram at `x`: each object comes from exactly one of them.
* Example: a cocone `c` under a functor of categories gives an object of the slice under its nerve.
  The cone point is `c.pt`, the legs are the legs of `c`, and the image under the nerve of a functor
  `G` is the object given by the image of `c` under `G`.
* Composition with a map and restriction along a map commute with the projections, send the cocone
  of a transformation to that of its composite or restriction, and are functorial.
* In the nerve of a preorder, the slice under a diagram has an object with cone point `x` exactly
  when `x` is an upper bound of the diagram.  So a cocone under a part of a diagram need not be the
  restriction of a cocone under the diagram: `2` bounds `1`, but not both `1` and `3`.
-/

namespace Published3.CoconeSliceSanity

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open CoconeSlice

variable {K L L' C D E : SSet.{u}}

/-! ### Objects of the slice -/

/-- Property: the cone point of the cocone of a natural transformation from `p` to the constant
diagram at `x` is `x`. -/
theorem apex_ofHomotopy {p : K ⟶ C} {x : C _⦋0⦌} (H : SSet.Homotopy p (SSet.const x)) :
    (apex p).app _ (ofHomotopy H) = x := by
  change SSet.yonedaEquiv (SSet.const x : Δ[0] ⟶ C) = x
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- Property: every object of the slice is the cocone of a natural transformation from `p` to the
constant diagram at its cone point. -/
theorem exists_ofHomotopy_eq (p : K ⟶ C) (s : (altSlice p) _⦋0⦌) :
    ∃ H : SSet.Homotopy p (SSet.const ((apex p).app _ s)), ofHomotopy H = s := by
  have hv : s.1.2 = SSet.const ((apex p).app _ s) := altSlice.snd_eq_const s
  let j : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hj : fst K Δ[0] ≫ j = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  refine ⟨homotopyOfCylinder (j ▷ Δ[1] ≫ s.1.1) ?_ ?_, altSlice.obj_ext ?_ hv.symm⟩
  · rw [SSet.ι₀_comp_assoc, s.2.1, lift_fst_assoc, Category.id_comp]
  · rw [SSet.ι₁_comp_assoc, s.2.2, hv, SSet.comp_const, SSet.comp_const]
  · change fst K Δ[0] ▷ Δ[1] ≫ j ▷ Δ[1] ≫ s.1.1 = s.1.1
    rw [← comp_whiskerRight_assoc, hj, id_whiskerRight, Category.id_comp]

/-- Property: two natural transformations from `p` to the constant diagram at `x` with the same
cocone are equal. -/
theorem ofHomotopy_injective (p : K ⟶ C) (x : C _⦋0⦌) :
    Function.Injective (ofHomotopy : SSet.Homotopy p (SSet.const x) → (altSlice p) _⦋0⦌) := by
  intro H H' h
  have h1 : fst K Δ[0] ▷ Δ[1] ≫ H.h = fst K Δ[0] ▷ Δ[1] ≫ H'.h := congrArg (fun s ↦ s.1.1) h
  let j : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have h2 := congrArg (fun g ↦ j ▷ Δ[1] ≫ g) h1
  simp only [← comp_whiskerRight_assoc] at h2
  rw [lift_fst, id_whiskerRight, Category.id_comp, Category.id_comp] at h2
  exact SSet.RelativeMorphism.Homotopy.ext h2

/-! ### Composition and restriction -/

/-- Property: composition with `F` takes the cone point to its image under `F`, naturally in the
cocone. -/
theorem map_comp_apex (F : C ⟶ D) (p : K ⟶ C) : map F p ≫ apex (p ≫ F) = apex p ≫ F := by
  ext n s
  exact SSet.yonedaEquiv_comp _ F

/-- Property: restriction along `i` keeps the cone point, naturally in the cocone. -/
theorem restrict_comp_apex (i : L ⟶ K) (p : K ⟶ C) : restrict i p ≫ apex (i ≫ p) = apex p :=
  rfl

/-- Property: composition with `F` sends the cocone of a natural transformation `H` to the cocone of
the composite of `H` with `F`. -/
theorem exists_map_ofHomotopy_eq (F : C ⟶ D) {p : K ⟶ C} {x : C _⦋0⦌}
    (H : SSet.Homotopy p (SSet.const x)) :
    ∃ H' : SSet.Homotopy (p ≫ F) (SSet.const (F.app _ x)), H'.h = H.h ≫ F ∧
      (map F p).app _ (ofHomotopy H) = ofHomotopy H' := by
  refine ⟨homotopyOfCylinder (H.h ≫ F) ?_ ?_, rfl, altSlice.obj_ext ?_ (SSet.const_comp x F)⟩
  · rw [← Category.assoc, H.h₀]
  · rw [← Category.assoc, H.h₁, SSet.const_comp]
  · exact Category.assoc _ _ _

/-- Property: restriction along `i` sends the cocone of a natural transformation `H` to the cocone
of the restriction of `H` along `i`. -/
theorem exists_restrict_ofHomotopy_eq (i : L ⟶ K) {p : K ⟶ C} {x : C _⦋0⦌}
    (H : SSet.Homotopy p (SSet.const x)) :
    ∃ H' : SSet.Homotopy (i ≫ p) (SSet.const x), H'.h = i ▷ Δ[1] ≫ H.h ∧
      (restrict i p).app _ (ofHomotopy H) = ofHomotopy H' := by
  refine ⟨homotopyOfCylinder (i ▷ Δ[1] ≫ H.h) ?_ ?_, rfl, altSlice.obj_ext ?_ rfl⟩
  · rw [SSet.ι₀_comp_assoc, H.h₀]
  · rw [SSet.ι₁_comp_assoc, H.h₁, SSet.comp_const]
  · change (i ▷ Δ[0]) ▷ Δ[1] ≫ fst K Δ[0] ▷ Δ[1] ≫ H.h = fst L Δ[0] ▷ Δ[1] ≫ i ▷ Δ[1] ≫ H.h
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]

/-- Property: composition with a composite is the composite of the compositions. -/
theorem map_comp (F : C ⟶ D) (G : D ⟶ E) (p : K ⟶ C) :
    map (F ≫ G) p = map F p ≫ map G (p ≫ F) := by
  rfl

/-- Property: restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (j : L' ⟶ L) (i : L ⟶ K) (p : K ⟶ C) :
    restrict (j ≫ i) p = restrict i p ≫ restrict j (i ≫ p) := by
  rfl

/-- Property: composition with the identity is the identity. -/
theorem map_id (p : K ⟶ C) : map (𝟙 C) p = 𝟙 (altSlice p) := by
  rfl

/-- Property: composition and restriction commute. -/
theorem restrict_map (i : L ⟶ K) (F : C ⟶ D) (p : K ⟶ C) :
    restrict i p ≫ map F (i ≫ p) = map F p ≫ restrict i (p ≫ F) := by
  rfl

/-! ### Cocones under a functor of categories -/

section Nerve

variable {J A B : Type u} [Category.{v} J] [Category.{v} A] [Category.{v} B]

/-- The natural transformation, between maps of nerves, of a cocone under a functor. -/
noncomputable def coconeHomotopy {G : J ⥤ A} (c : Cocone G) :
    SSet.Homotopy (nerveMap G) (SSet.const (nerveEquiv.symm c.pt)) :=
  homotopyOfCylinder (nerveCocone c) (ι₀_nerveCocone c) (ι₁_nerveCocone c)

/-- Example: the legs of the object of the slice that a cocone `c` under a functor gives are the
legs of `c`. -/
theorem legEdge_ofHomotopy_coconeHomotopy {G : J ⥤ A} (c : Cocone G) (j : J) :
    altSlice.legEdge (ofHomotopy (coconeHomotopy c)) (nerveEquiv.symm j) =
      ComposableArrows.mk₁ (c.ι.app j) :=
  (altSlice.legEdge_coconeVertexOf (nerveCocone c) _ _ _ _).trans
    ((component_eq_app_σ (nerveCocone c) (nerveEquiv.symm j)).symm.trans
      (component_nerveHomotopy c.ι j))

/-- Example: every object of the slice under the nerve of a functor is given by a cocone under the
functor. -/
theorem exists_ofHomotopy_coconeHomotopy_eq {G : J ⥤ A} (s : (altSlice (nerveMap G)) _⦋0⦌) :
    ∃ c : Cocone G, ofHomotopy (coconeHomotopy c) = s := by
  obtain ⟨c, h, hl⟩ := altSlice.exists_cocone s
  refine ⟨c, altSlice.vertex_ext ((apex_ofHomotopy _).trans h.symm) fun k ↦ ?_⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  rw [legEdge_ofHomotopy_coconeHomotopy, hl]

/-- Example: composition with the nerve of a functor `G'` sends the object given by a cocone `c` to
the object given by the image of `c` under `G'`. -/
theorem map_ofHomotopy_coconeHomotopy {G : J ⥤ A} (G' : A ⥤ B) (c : Cocone G) :
    (map (nerveMap G') (nerveMap G)).app _ (ofHomotopy (coconeHomotopy c)) =
      ofHomotopy (coconeHomotopy (G'.mapCocone c)) := by
  have h₀ : (ComposableArrows.mk₀ c.pt) ⋙ G' = ComposableArrows.mk₀ (G'.obj c.pt) :=
    ComposableArrows.ext₀ rfl
  have h₁ (j : J) : (ComposableArrows.mk₁ (c.ι.app j)) ⋙ G' =
      ComposableArrows.mk₁ (G'.map (c.ι.app j)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine altSlice.vertex_ext (p := nerveMap (G ⋙ G')) ?_ fun k ↦ ?_
  · exact (congrArg ((nerveMap G').app _) (apex_ofHomotopy (coconeHomotopy c))).trans
      (h₀.trans (apex_ofHomotopy (coconeHomotopy (G'.mapCocone c))).symm)
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    exact (congrArg ((nerveMap G').app _) (legEdge_ofHomotopy_coconeHomotopy c j)).trans
      ((h₁ j).trans (legEdge_ofHomotopy_coconeHomotopy (G'.mapCocone c) j).symm)

end Nerve

/-! ### Cocones in a preorder -/

/-- Example: in the nerve of a preorder, the slice under `p` has an object with cone point `x`
exactly when `x` is an upper bound of the diagram `p`. -/
theorem exists_apex_eq_iff {P : Type u} [Preorder P] (p : K ⟶ nerve P) (x : P) :
    (∃ s : (altSlice p) _⦋0⦌, (apex p).app _ s = nerveEquiv.symm x) ↔
      ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≤ x := by
  refine ⟨?_, fun h ↦ altSlice.nerve_exists_vertex x h⟩
  rintro ⟨s, hs⟩ k
  have h := altSlice.nerve_le_proj s k
  rwa [show (altSlice.proj p).app _ s = nerveEquiv.symm x from hs, Equiv.apply_symm_apply] at h

/-- Non-example: a cocone under the source of a morphism need not be the restriction of a cocone
under the morphism.  For `1 ≤ 3` in the natural numbers, `2` is the cone point of a cocone under `1`
and of no cocone under the diagram `1 ≤ 3`. -/
theorem exists_forall_restrict_ne :
    ∃ (p : Δ[1] ⟶ nerve ℕ) (s : (altSlice (SSet.stdSimplex.δ 1 ≫ p)) _⦋0⦌),
      ∀ t : (altSlice p) _⦋0⦌, (restrict (SSet.stdSimplex.δ 1) p).app _ t ≠ s := by
  let τ : nerve ℕ _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (show 1 ≤ 3 by decide))
  let p : Δ[1] ⟶ nerve ℕ := SSet.yonedaEquiv.symm τ
  obtain ⟨s, hs⟩ := (exists_apex_eq_iff (SSet.stdSimplex.δ 1 ≫ p) 2).2 fun k ↦ by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    change (1 : ℕ) ≤ 2
    decide
  refine ⟨p, s, fun t ht ↦ ?_⟩
  have h2 := (exists_apex_eq_iff p 2).1 ⟨t, ?_⟩ (SSet.stdSimplex.obj₀Equiv.symm 1)
  · exact absurd (show (3 : ℕ) ≤ 2 from h2) (by decide)
  · rw [← hs, ← ht]
    rfl

end Published3.CoconeSliceSanity
