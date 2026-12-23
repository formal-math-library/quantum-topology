import Canon.Topology.Homotopy.Cofiber
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

universe u

open Set CategoryTheory AlgebraicTopology Simplicial

namespace CofiberSanity

/-- Over `a ∈ A` the whole segment `{a} × I` of `Mf` becomes the single point `f a` of `Mf` rel `A`.
Catalogue: ht-con-relative-mapping-cylinder-mapping-cylinder-rel-a. -/
theorem mappingCylinderRel_segment_collapsed {Z X : Type u} [TopologicalSpace Z]
    [TopologicalSpace X] (f : C(Z, X)) (A : Set Z) (a : Z) (ha : a ∈ A) (t : unitInterval) :
    ContinuousMap.MappingCylinderRel.proj f A (AdjunctionSpace.inr (a, t)) =
      ContinuousMap.MappingCylinderRel.proj f A (AdjunctionSpace.inl (f a)) :=
  Quot.sound ⟨a, ha, t, rfl, rfl⟩

/-- With `A = ∅` nothing is collapsed: for `1 : * → *` the free end `[*, 0]` of the cylinder stays
distinct from the point `* ∈ X`.
Catalogue: ht-con-relative-mapping-cylinder-mapping-cylinder-rel-a. -/
theorem mappingCylinderRel_empty_not_collapsed :
    ContinuousMap.MappingCylinderRel.proj (ContinuousMap.id PUnit.{1}) ∅
        (AdjunctionSpace.inr (PUnit.unit, 0)) ≠
      ContinuousMap.MappingCylinderRel.proj (ContinuousMap.id PUnit.{1}) ∅
        (AdjunctionSpace.inl PUnit.unit) := by
  intro h
  let g : (ContinuousMap.id PUnit.{1}).MappingCylinderRel ∅ → ℝ :=
    Quot.lift (Quot.lift (Sum.elim (fun _ ↦ 1) fun p ↦ (p.2 : ℝ))
      (by rintro _ _ ⟨a⟩; exact Set.Icc.coe_one)) (by rintro _ _ ⟨a, ha, _⟩; simp at ha)
  have h' := congrArg g h
  change (0 : ℝ) = 1 at h'
  exact zero_ne_one h'

/-- The mapping cylinder of `{1} → {0}` (a copy of `I`), the test space below. -/
abbrev EndpointCylinder : Type :=
  (ContinuousMap.const ↥({1} : Set unitInterval)
    (⟨0, rfl⟩ : ↥({0} : Set unitInterval))).AttachingMappingCylinder

/-- The endpoint `0` of `I` has a mapping cylinder neighbourhood: `N = I` with boundary `B = {1}`,
`Mf ≅ I` for the map `{1} → {0}` (a one-dimensional instance of Hatcher's thick letters).
Catalogue: ht-def-mapping-cylinder-neighborhood. -/
theorem endpoint_has_mappingCylinderNeighborhood :
    Nonempty (({0} : Set unitInterval).MappingCylinderNeighborhood) := by
  have key₀ : ∀ t : unitInterval, t = 1 →
      (AdjunctionSpace.inr (⟨1, rfl⟩, t) : EndpointCylinder) = AdjunctionSpace.inl ⟨0, rfl⟩ := by
    rintro _ rfl
    exact Quot.sound (.glue _)
  exact ⟨{
    N := univ
    B := {1}
    B_subset := subset_univ _
    isClosed := isClosed_univ
    isOpen_diff := isOpen_univ.sdiff isClosed_singleton
    subset_diff := singleton_subset_iff.2 ⟨mem_univ _, fun h ↦ by
      simpa using congrArg Subtype.val (mem_singleton_iff.1 h)⟩
    f := .const _ ⟨0, rfl⟩
    homeo :=
      { toFun := AdjunctionSpace.desc ⟨fun _ ↦ ⟨0, trivial⟩, continuous_const⟩
          ⟨fun p ↦ ⟨unitInterval.symm p.2, trivial⟩,
            (unitInterval.continuous_symm.comp continuous_snd).subtype_mk _⟩
          fun _ ↦ Subtype.ext unitInterval.symm_one
        invFun := fun s ↦ (AdjunctionSpace.inr (⟨1, rfl⟩, unitInterval.symm s.1) : EndpointCylinder)
        left_inv := by
          intro q
          induction q using Quot.ind with
          | mk q =>
            rcases q with ⟨a, ha⟩ | ⟨⟨b, hb⟩, t⟩
            · obtain rfl : a = 0 := ha
              exact key₀ _ unitInterval.symm_zero
            · obtain rfl : b = 1 := hb
              exact congrArg (fun s ↦ (AdjunctionSpace.inr (⟨1, rfl⟩, s) : EndpointCylinder))
                (unitInterval.symm_symm t)
        right_inv := fun s ↦ Subtype.ext (unitInterval.symm_symm s.1)
        continuous_toFun := ContinuousMap.continuous _
        continuous_invFun := AdjunctionSpace.inr.continuous.comp (continuous_const.prodMk
          (unitInterval.continuous_symm.comp continuous_subtype_val)) }
    homeo_inl := fun a ↦ (mem_singleton_iff.1 a.2).symm
    homeo_inr := fun b ↦ unitInterval.symm_zero.trans (mem_singleton_iff.1 b.2).symm }⟩

/-- The mapping cylinder neighbourhood of the endpoint `0 ∈ I` as data (the structure itself, not
its `Nonempty`): `N = I`, boundary `B = {1}`, `f : {1} → {0}` and `Mf ≅ I`, `(1, t) ↦ 1 - t`; the
same collar as `endpoint_has_mappingCylinderNeighborhood`.
Catalogue: ht-def-mapping-cylinder-neighborhood. -/
noncomputable def endpointCylinderNbhd : ({0} : Set unitInterval).MappingCylinderNeighborhood where
  N := univ
  B := {1}
  B_subset := subset_univ _
  isClosed := isClosed_univ
  isOpen_diff := isOpen_univ.sdiff isClosed_singleton
  subset_diff := singleton_subset_iff.2 ⟨mem_univ _, fun h ↦ by
    simpa using congrArg Subtype.val (mem_singleton_iff.1 h)⟩
  f := .const _ ⟨0, rfl⟩
  homeo :=
    { toFun := AdjunctionSpace.desc ⟨fun _ ↦ ⟨0, trivial⟩, continuous_const⟩
        ⟨fun p ↦ ⟨unitInterval.symm p.2, trivial⟩,
          (unitInterval.continuous_symm.comp continuous_snd).subtype_mk _⟩
        fun _ ↦ Subtype.ext unitInterval.symm_one
      invFun := fun s ↦ (AdjunctionSpace.inr (⟨1, rfl⟩, unitInterval.symm s.1) : EndpointCylinder)
      left_inv := by
        have key₀ : ∀ t : unitInterval, t = 1 →
            (AdjunctionSpace.inr (⟨1, rfl⟩, t) : EndpointCylinder) =
              AdjunctionSpace.inl ⟨0, rfl⟩ := by
          rintro _ rfl
          exact Quot.sound (.glue _)
        intro q
        induction q using Quot.ind with
        | mk q =>
          rcases q with ⟨a, ha⟩ | ⟨⟨b, hb⟩, t⟩
          · obtain rfl : a = 0 := ha
            exact key₀ _ unitInterval.symm_zero
          · obtain rfl : b = 1 := hb
            exact congrArg (fun s ↦ (AdjunctionSpace.inr (⟨1, rfl⟩, s) : EndpointCylinder))
              (unitInterval.symm_symm t)
      right_inv := fun s ↦ Subtype.ext (unitInterval.symm_symm s.1)
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := AdjunctionSpace.inr.continuous.comp (continuous_const.prodMk
        (unitInterval.continuous_symm.comp continuous_subtype_val)) }
  homeo_inl := fun a ↦ (mem_singleton_iff.1 a.2).symm
  homeo_inr := fun b ↦ unitInterval.symm_zero.trans (mem_singleton_iff.1 b.2).symm

/-- A mapping cylinder neighbourhood `N` of `A` is a neighbourhood of `A`.
Catalogue: ht-def-mapping-cylinder-neighborhood. -/
theorem mappingCylinderNeighborhood_mem_nhdsSet {X : Type u} [TopologicalSpace X] {A : Set X}
    (m : A.MappingCylinderNeighborhood) : m.N ∈ nhdsSet A :=
  Filter.mem_of_superset (m.isOpen_diff.mem_nhdsSet.2 m.subset_diff) sdiff_subset

/-- `S(1_X) = 1_{SX}`.
Catalogue: ht-con-suspension-of-a-map. -/
theorem unreducedSuspension_map_id (X : Type u) [TopologicalSpace X] :
    UnreducedSuspension.map (ContinuousMap.id X) = ContinuousMap.id _ := by
  ext q
  induction q using Quot.ind with
  | mk q => rcases q with (_ | _) | _ <;> rfl

/-- `S(g ∘ f) = Sg ∘ Sf`.
Catalogue: ht-con-suspension-of-a-map. -/
theorem unreducedSuspension_map_comp {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (f : C(X, Y)) (g : C(Y, W)) :
    UnreducedSuspension.map (g.comp f) =
      (UnreducedSuspension.map g).comp (UnreducedSuspension.map f) := by
  ext q
  induction q using Quot.ind with
  | mk q => rcases q with (_ | _) | _ <;> rfl

/-- `Sf` sends the south pole to the south pole and the north pole to the north pole.
Catalogue: ht-con-suspension-of-a-map. -/
theorem unreducedSuspension_map_poles {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    UnreducedSuspension.map f (UnreducedSuspension.south X) = UnreducedSuspension.south Y ∧
      UnreducedSuspension.map f (UnreducedSuspension.north X) = UnreducedSuspension.north Y :=
  ⟨rfl, rfl⟩

/-- Hatcher's convention: `(x, y, 0) ∼ x` and `(x, y, 1) ∼ y` in `X ∗ Y`.
Catalogue: ht-def-join-3. -/
theorem joinSpace_mk_ends {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) :
    JoinSpace.mk X Y ((x, y), 0) = JoinSpace.inl X Y x ∧
      JoinSpace.mk X Y ((x, y), 1) = JoinSpace.inr X Y y :=
  ⟨Quot.sound (.glue (Sum.inl (x, y))), Quot.sound (.glue (Sum.inr (x, y)))⟩

/-- `∅ ∗ Y ≅ Y` (the empty space is the unit of the join, as `C∅ = *`).
Catalogue: ht-def-join-3. -/
theorem joinSpace_empty_left (Y : Type u) [TopologicalSpace Y] :
    Nonempty (JoinSpace PEmpty.{u + 1} Y ≃ₜ Y) :=
  ⟨{ toFun := AdjunctionSpace.desc ⟨Sum.elim PEmpty.elim id,
       continuous_of_discreteTopology.sumElim continuous_id⟩ ⟨fun p ↦ p.1.2, by fun_prop⟩
       (by rintro (⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩))
     invFun := JoinSpace.inr PEmpty Y
     left_inv := by
       intro q
       induction q using Quot.ind with
       | mk q =>
         rcases q with (⟨⟨⟩⟩ | _) | ⟨⟨⟨⟩, _⟩, _⟩
         rfl
     right_inv := fun _ ↦ rfl
     continuous_toFun := ContinuousMap.continuous _
     continuous_invFun := ContinuousMap.continuous _ }⟩

/-- The homeomorphism `X ∗ ∅ ≅ X`. -/
def joinEmptyRight (X : Type u) [TopologicalSpace X] : JoinSpace X PEmpty.{u + 1} ≃ₜ X where
  toFun := AdjunctionSpace.desc ⟨Sum.elim id PEmpty.elim,
      continuous_id.sumElim continuous_of_discreteTopology⟩ ⟨fun p ↦ p.1.1, by fun_prop⟩
    (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩))
  invFun := JoinSpace.inl X PEmpty
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk q =>
      rcases q with (_ | ⟨⟨⟩⟩) | ⟨⟨_, ⟨⟩⟩, _⟩
      rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- The iterated join of a single space `X` is `X` (the empty join is `∅`, not a point).
Catalogue: ht-def-join-3. -/
theorem iteratedJoin_one (X : TopCat.{u}) :
    Nonempty (TopCat.iteratedJoin (fun _ : Fin 1 ↦ X) ≃ₜ X) :=
  ⟨joinEmptyRight X⟩

/-- The join of two points is a segment: `* ∗ * ≅ I`.
Catalogue: ht-def-join-3. -/
theorem joinSpace_point_point : Nonempty (JoinSpace PUnit.{1} PUnit.{1} ≃ₜ unitInterval) :=
  ⟨{ toFun := AdjunctionSpace.desc ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1),
       continuous_const.sumElim continuous_const⟩ ⟨Prod.snd, continuous_snd⟩
       (by rintro (_ | _) <;> rfl)
     invFun := fun t ↦ JoinSpace.mk _ _ ((PUnit.unit, PUnit.unit), t)
     left_inv := by
       intro q
       induction q using Quot.ind with
       | mk q =>
         rcases q with (⟨⟩ | ⟨⟩) | ⟨⟨⟨⟩, ⟨⟩⟩, t⟩
         · exact Quot.sound (.glue (Sum.inl (PUnit.unit, PUnit.unit)))
         · exact Quot.sound (.glue (Sum.inr (PUnit.unit, PUnit.unit)))
         · rfl
     right_inv := fun _ ↦ rfl
     continuous_toFun := ContinuousMap.continuous _
     continuous_invFun :=
       (JoinSpace.mk _ _).continuous.comp (continuous_const.prodMk continuous_id) }⟩

/-- The standard 1-simplex `Δ¹` is the join of two points (via Mathlib's
`stdSimplex`).
Catalogue: ht-def-simplex-2. -/
theorem stdSimplex_two_homeomorph_join :
    Nonempty (stdSimplex ℝ (Fin 2) ≃ₜ JoinSpace PUnit.{1} PUnit.{1}) := by
  obtain ⟨e⟩ := joinSpace_point_point
  exact ⟨stdSimplexHomeomorphUnitInterval.trans e.symm⟩

/-- Degenerate case `n = 0`: the join of no points (`TopCat.iteratedJoin`) is empty, and so is the
simplex `Δ⁻¹ = stdSimplex ℝ (Fin 0)`.
Catalogue: ht-def-simplex-2. -/
theorem iteratedJoin_zero_isEmpty_and_stdSimplex_zero :
    IsEmpty (TopCat.iteratedJoin (fun _ : Fin 0 ↦ TopCat.of PUnit.{1})) ∧
      stdSimplex ℝ (Fin 0) = ∅ := by
  refine ⟨inferInstanceAs (IsEmpty PEmpty), eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_⟩
  have h := hx.2
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

/-- Mathlib's `stdSimplex ℝ (Fin n)` is the source's simplex
`Δⁿ⁻¹ = {(t₁, …, tₙ) ∈ ℝⁿ | t₁ + ⋯ + tₙ = 1, tᵢ ≥ 0}`, the defining condition unfolded.
Catalogue: ht-def-simplex-2. -/
theorem stdSimplex_mathlib_agreement (n : ℕ) (t : Fin n → ℝ) :
    t ∈ stdSimplex ℝ (Fin n) ↔ (∑ i, t i = 1) ∧ ∀ i, 0 ≤ t i :=
  and_comm

/-- The inclusion `Q → C_g` composed with `g : P → Q` is nullhomotopic, through the cone. -/
theorem incl_comp_nullhomotopic {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (g : C(P, Q)) : ((ContinuousMap.AttachingMappingCone.incl g).comp g).Nullhomotopic :=
  ⟨AdjunctionSpace.inr (UnreducedCone.vertex P),
    ⟨{ toFun := fun q ↦ AdjunctionSpace.inr (UnreducedCone.mk P (q.2, unitInterval.symm q.1))
       continuous_toFun := AdjunctionSpace.inr.continuous.comp ((UnreducedCone.mk P).continuous.comp
         (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst)))
       map_zero_left := fun p ↦ by
         have e : ∀ t : unitInterval, t = 1 → (AdjunctionSpace.inr (UnreducedCone.mk P (p, t)) :
             g.AttachingMappingCone) = ContinuousMap.AttachingMappingCone.incl g (g p) := by
           rintro _ rfl
           exact Quot.sound (.glue p)
         exact e _ unitInterval.symm_zero
       map_one_left := fun p ↦ by
         have e : ∀ t : unitInterval, t = 0 → (AdjunctionSpace.inr (UnreducedCone.mk P (p, t)) :
             g.AttachingMappingCone) = AdjunctionSpace.inr (UnreducedCone.vertex P) := by
           rintro _ rfl
           exact congrArg (fun c ↦ (AdjunctionSpace.inr c : g.AttachingMappingCone))
             (Quot.sound (.glue p))
         exact e _ unitInterval.symm_one }⟩⟩

/-- The Puppe sequence of `f : A → X` starts `A → X → X ∪ CA`, the last map the inclusion.
Catalogue: ht-con-puppe-sequence. -/
theorem puppeSequence_start {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) :
    (ContinuousMap.puppeSequence f).obj 0 = TopCat.of A ∧
      (ContinuousMap.puppeSequence f).obj 1 = TopCat.of X ∧
      (ContinuousMap.puppeSequence f).obj 2 = TopCat.of f.AttachingMappingCone ∧
      (ContinuousMap.puppeSequence f).map (homOfLE (Nat.le_add_right 1 1)) =
        TopCat.ofHom (ContinuousMap.AttachingMappingCone.incl f) :=
  ⟨rfl, rfl, rfl, Functor.ofSequence_map_homOfLE_succ _ 1⟩

/-- Any two consecutive maps of the Puppe sequence compose to a nullhomotopic map.
Catalogue: ht-con-puppe-sequence. -/
theorem puppeStages_comp_nullhomotopic {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) (k : ℕ) :
    ((ContinuousMap.puppeStages f (k + 1)).2.2.comp
      (ContinuousMap.puppeStages f k).2.2).Nullhomotopic :=
  incl_comp_nullhomotopic (ContinuousMap.puppeStages f k).2.2

end CofiberSanity
