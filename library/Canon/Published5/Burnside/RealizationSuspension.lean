/-
The realisation of a suspended spatial refinement and the suspension of the realisation.
-/
import Canon.Lemmas.Burnside.RealizationMap
import Canon.Lemmas.Published5.AddCoordinate
import Canon.Published5.Burnside.Suspension

/-!
# Realisations of suspended spatial refinements

Let `R` be a `k`-dimensional spatial refinement of a cube-shaped diagram in the Burnside category.
The space of its realisation is the homotopy colimit of wedges of `k`-spheres, with points
`(fₘ, …, f₁; t₁, …, tₘ; a)`. The little boxes of the suspended refinement are the products
`[0, 1] × B` for the little boxes `B` of `R`, so giving the point `a` of a wedge of `k`-spheres one
more coordinate `s`, in the first place, commutes with the maps of the two diagrams, for every `s`.
Hence a pair of a point of the one homotopy colimit and a point `s` of the interval gives a point of
the other. This is a homeomorphism from the reduced suspension of the space of the realisation of
`R` to the space of the realisation of the suspended refinement.

## Main definitions

* `Published5.Burnside.SpatialRefinement.realizationSuspensionHomeomorph R`: the homeomorphism.
-/

universe v w w' u₁ u

open CategoryTheory BoxMap Burnside HomotopyCoherentDiagram PointedTopCat

namespace Published5

namespace Burnside

section HocolimMap

variable {C : Type u₁} [Category.{v} C] {X : C → Type w} {X' : C → Type w'}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}

/-- The maps of homotopy colimits that a continuous family of strict maps of diagrams induces form
a continuous family, if the space of parameters is locally compact. -/
theorem continuous_hocolimMap {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (φ : T → StrictMap F G) (hφ : ∀ c, Continuous fun q : X c × T => (φ q.2).toFun c q.1) :
    Continuous fun q : (Hocolim F).right × T => Hocolim.map (φ q.2) q.1 := by
  have hp : ∀ {x y : C} (p : Quiver.Path x y), Continuous
      fun q : ((Fin p.length → unitInterval) × X x) × T =>
        Hocolim.mk G p q.1.1 ((φ q.2).toFun x q.1.2) := fun {x _} p =>
    (Hocolim.continuous_mk G p).comp ((continuous_fst.comp continuous_fst).prodMk
      ((hφ x).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have h : ∀ z : (Hocolim F).right, Continuous fun r => Hocolim.map (φ r) z := by
    intro z
    induction z using Hocolim.induction_on with
    | base => exact continuous_const
    | mk p t a => exact (hp p).comp (Continuous.prodMk_right (t, a))
  exact ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun z => ⟨fun r => Hocolim.map (φ r) z, h z⟩, Hocolim.continuous_of_comp_mk F fun p =>
      ContinuousMap.continuous_of_continuous_uncurry _ (hp p)⟩

end HocolimMap

variable {k : ℕ}

/-- Adding the coordinate `r` is a strict map from the diagram of a spatial refinement to the
diagram of its suspension. -/
noncomputable def suspendStrictMap (r : unitInterval) {C : Type u₁} [Category.{v} C]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} (R : SpatialRefinement F k) :
    StrictMap R.diagram (SpatialRefinement.suspend R).diagram where
  toFun _ := ⟨addCoord r, continuous_addCoord.comp (continuous_id.prodMk continuous_const)⟩
  map_pt _ := rfl
  map_map p t a := (induced_intervalProd _ _ (R.boxes p t) r a).trans
    (congrArg (addCoord r) (R.map_eq p t a).symm)

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The map from the suspension of the space of the realisation of `R` to the space of the
realisation of the suspension of `R`: it sends the class of a pair of a point
`(fₘ, …, f₁; t₁, …, tₘ; a)` and of `s` in `[0, 1]` to the point `(fₘ, …, f₁; t₁, …, tₘ; a')`, where
`a'` has the coordinate `s`, followed by the coordinates of `a` in the same box. -/
noncomputable def realizationSuspensionMap (R : SpatialRefinement F k) :
    C((suspension.obj R.realization.space).right,
      (SpatialRefinement.suspend R).realization.space.right) where
  toFun := Quot.lift
    (fun z => Hocolim.map (CubePlus.extendStrictMap (suspendStrictMap z.2 R)) z.1) (by
      have h : ∀ z : R.realization.space.right × unitInterval,
          SuspensionCollapsed R.realization.space.pt z →
          Hocolim.map (CubePlus.extendStrictMap (suspendStrictMap z.2 R)) z.1 =
            (SpatialRefinement.suspend R).realization.space.pt := by
        rintro ⟨z, r⟩ (rfl | h)
        · rfl
        · induction z using Hocolim.induction_on with
          | base => rfl
          | @mk x y p t a =>
            refine (congrArg (Hocolim.mk _ p t) ?_).trans (Hocolim.mk_base _ p t)
            cases x with
            | star => rfl
            | vertex v => exact addCoord_eq_base h a
      exact fun a b hab => (h a hab.1).trans (h b hab.2).symm)
  continuous_toFun := continuous_quot_lift _ (continuous_hocolimMap
    (fun r => CubePlus.extendStrictMap (suspendStrictMap r R)) fun x => by
      cases x with
      | star => exact continuous_const
      | vertex v => exact continuous_addCoord)

/-- The inverse of `realizationSuspensionMap R` on the pieces of the homotopy colimit: the first
coordinate of a point of a box is removed, and becomes the coordinate of the suspension. -/
noncomputable def realizationSuspensionInv (R : SpatialRefinement F k) :
    ∀ ⦃x y : CubePlus n⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) →
      CubePlus.Space (fun v => Wedge (F.obj ⟨v⟩).carrier (k + 1)) x →
        (suspension.obj R.realization.space).right
  | .vertex v, _, p, t => liftWedge (suspension.obj R.realization.space).pt
      (fun x q => Quot.mk _
        (Hocolim.mk (CubePlus.extend R.diagram) p t (Wedge.mk x (Fin.tail q)), q 0))
      fun x q ⟨j, hj⟩ => by
        refine Quot.sound ⟨?_, .inr (.inl rfl)⟩
        induction j using Fin.cases with
        | zero => exact .inr hj
        | succ j =>
          exact .inl ((congrArg (Hocolim.mk (CubePlus.extend R.diagram) p t)
            (Wedge.mk_eq_base x ⟨j, hj⟩)).trans (Hocolim.mk_base _ p t))
  | .star, _, _, _ => fun _ => (suspension.obj R.realization.space).pt

/-- The value of the inverse at a point with an added coordinate. -/
theorem realizationSuspensionInv_map (R : SpatialRefinement F k) {x y : CubePlus n}
    (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : CubePlus.Space (fun v => Wedge (F.obj ⟨v⟩).carrier k) x) (r : unitInterval) :
    realizationSuspensionInv R p t (CubePlus.Space.map (fun _ => addCoord r) x a) =
      Quot.mk _ (Hocolim.mk (CubePlus.extend R.diagram) p t a, r) := by
  have h : ∀ b, SuspensionCollapsed R.realization.space.pt b →
      (suspension.obj R.realization.space).pt = Quot.mk _ b := fun b hb =>
    Quot.sound ⟨.inr (.inl rfl), hb⟩
  cases x with
  | star => exact h _ (.inl (Hocolim.mk_base _ p t))
  | vertex v =>
    change BoxMap.Wedge _ k at a
    induction a using Wedge.ind with
    | hbase => exact h _ (.inl (Hocolim.mk_base _ p t))
    | hmk x q => rfl

/-- The inverse is continuous on the pieces of the homotopy colimit. -/
theorem continuous_realizationSuspensionInv (R : SpatialRefinement F k) {x y : CubePlus n}
    (p : Quiver.Path x y) :
    Continuous fun q : (Fin p.length → unitInterval) ×
      CubePlus.Space (fun v => Wedge (F.obj ⟨v⟩).carrier (k + 1)) x =>
        realizationSuspensionInv R p q.1 q.2 := by
  cases x with
  | star => exact continuous_const
  | vertex v =>
    exact (continuous_uncurry_wedge (φ := fun z t => realizationSuspensionInv R p t z)
      continuous_const fun x => continuous_quot_mk.comp
        (((Hocolim.continuous_mk (CubePlus.extend R.diagram) p).comp
          (continuous_snd.prodMk ((Wedge.continuous_mk x).comp (continuous_pi fun j =>
            (continuous_apply j.succ).comp continuous_fst)))).prodMk
          ((continuous_apply 0).comp continuous_fst))).comp continuous_swap

/-- Every point of the spaces of the extended diagram of the suspension comes from adding a
coordinate. -/
theorem exists_spaceMap_addCoord_eq (x : CubePlus n)
    (b : CubePlus.Space (fun v => Wedge (F.obj ⟨v⟩).carrier (k + 1)) x) :
    ∃ r a, CubePlus.Space.map (X := fun v => Wedge (F.obj ⟨v⟩).carrier k)
      (fun _ => addCoord r) x a = b := by
  cases x with
  | star => exact ⟨0, PUnit.unit, rfl⟩
  | vertex v =>
    change BoxMap.Wedge _ (k + 1) at b
    induction b using Wedge.ind with
    | hbase => exact ⟨0, Wedge.base, rfl⟩
    | hmk x q =>
      exact ⟨q 0, Wedge.mk x (Fin.tail q), congrArg (Wedge.mk x) (Fin.cons_self_tail q)⟩

/-- The map from the suspension of the realisation of a spatial refinement to the realisation of
its suspension is a homeomorphism. -/
theorem isHomeomorph_realizationSuspensionMap (R : SpatialRefinement F k) :
    IsHomeomorph (realizationSuspensionMap R) := by
  refine isHomeomorph_iff_exists_inverse.2 ⟨(realizationSuspensionMap R).continuous,
    Hocolim.lift _ (suspension.obj R.realization.space).pt (realizationSuspensionInv R)
      (Hocolim.cellsLift_eq_of_hocolimRel _ _ _ ?_ ?_ ?_ ?_ ?_ ?_), ?_, ?_,
    Hocolim.continuous_lift _ _ _ _ fun _ _ p => continuous_realizationSuspensionInv R p⟩
  · intro x y q t b
    obtain ⟨r, a, rfl⟩ := exists_spaceMap_addCoord_eq x b
    rw [realizationSuspensionInv_map, realizationSuspensionInv_map, Hocolim.mk_id_first]
  · intro w x y z p f q t b
    obtain ⟨r, a, rfl⟩ := exists_spaceMap_addCoord_eq w b
    rw [realizationSuspensionInv_map, realizationSuspensionInv_map, Hocolim.mk_id_later]
  · intro w x y z p f q t b ht
    obtain ⟨r, a, rfl⟩ := exists_spaceMap_addCoord_eq w b
    rw [realizationSuspensionInv_map, Hocolim.mk_zero _ p f q t a ht,
      ← realizationSuspensionInv_map]
    exact congrArg (realizationSuspensionInv R q _)
      (CubePlus.extend_map_spaceMap (suspendStrictMap r R) (p.cons f) _ a).symm
  · intro w x y z z' p f g q t b ht
    obtain ⟨r, a, rfl⟩ := exists_spaceMap_addCoord_eq w b
    rw [realizationSuspensionInv_map, realizationSuspensionInv_map,
      Hocolim.mk_one _ p f g q t a ht]
  · intro x y z p f t b ht
    obtain ⟨r, a, rfl⟩ := exists_spaceMap_addCoord_eq x b
    rw [realizationSuspensionInv_map, realizationSuspensionInv_map,
      Hocolim.mk_one_last _ p f t a ht]
  · intro x y p t
    cases x <;> rfl
  · intro z
    induction z using Quot.ind with
    | mk z =>
      obtain ⟨z, r⟩ := z
      induction z using Hocolim.induction_on with
      | base => exact Quot.sound ⟨.inr (.inl rfl), .inl rfl⟩
      | mk p t a => exact realizationSuspensionInv_map R p t a r
  · intro z
    induction z using Hocolim.induction_on with
    | base => rfl
    | @mk x y p t b =>
      obtain ⟨r, a, rfl⟩ := exists_spaceMap_addCoord_eq x b
      rw [Hocolim.lift_mk, realizationSuspensionInv_map]
      rfl

/-- **The suspension of the realisation** of a cube-shaped diagram in the Burnside category: for a
`k`-dimensional spatial refinement `R`, the based homeomorphism from the reduced suspension of the
homotopy colimit of the diagram of `R` on `2^n_+` to the homotopy colimit of the diagram of the
suspended refinement, whose little boxes are the products `[0, 1] × B` for the little boxes `B` of
`R`. It sends the class of a pair of a point `(fₘ, …, f₁; t₁, …, tₘ; a)` and of `s` in `[0, 1]` to
the point `(fₘ, …, f₁; t₁, …, tₘ; a')`, where `a'` has the coordinate `s`, followed by the
coordinates of `a` in the same box.

See more: lawson-lipshitz-sarkar-burnside p.51
See more: lawson-lipshitz-sarkar-burnside p.53
Convention: this is the equivalence `Σ hocolim F̃ₖ⁺ ≃ hocolim F̃ₖ₊₁⁺` of p.51 alone; for the compatible refinements of p.53 it is a homeomorphism. -/
noncomputable def SpatialRefinement.realizationSuspensionHomeomorph (R : SpatialRefinement F k) :
    (suspension.obj R.realization.space).right ≃ₜ
      (SpatialRefinement.suspend R).realization.space.right :=
  (isHomeomorph_realizationSuspensionMap R).homeomorph

end Burnside

end Published5
