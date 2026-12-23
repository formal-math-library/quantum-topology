import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal.Sanity

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject MonoidalSanity

namespace QT.Witnesses.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal

/-- In the Delta-generated coreflection of a space whose paths are constant, every path
is constant. -/
theorem eq_of_joined_coreflect {T : TopCat.{0}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

/-- The nerve of `SingleObj (ℤ/2)` has a single vertex in degree `0`. -/
theorem nerve_sub (c : SimplexCategoryᵒᵖ) (hc : c.unop.len = 0)
    (a b : (nerve (SingleObj Z2)).obj c) : a = b := by
  induction c using Opposite.rec with | op c => ?_
  obtain ⟨n⟩ := c
  obtain rfl : n = 0 := hc
  exact ComposableArrows.ext₀ rfl

/-- Every level of the nerve of `SingleObj (ℤ/2)` is inhabited. -/
def nerve_pt (c : SimplexCategoryᵒᵖ) : (nerve (SingleObj Z2)).obj c :=
  (Functor.const _).obj (SingleObj.star Z2)

/-- The nerve of `SingleObj (ℤ/2)` as a simplicial object in `TopCat` with discrete levels. -/
abbrev bz2Top : SimplicialObject TopCat.{0} :=
  nerve (SingleObj Z2) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated ⋙
    DeltaGenerated.deltaGeneratedToTop

/-- Every path in a level of `bz2Top` is constant. -/
theorem bz2Top_joined {k : ℕ} (a b : bz2Top _⦋k⦌) (h : Joined a b) : a = b :=
  eq_of_joined_discrete (Y := (nerve (SingleObj Z2)).obj (op ⦋k⦌)) a b h

/-- The discrete nerve of `SingleObj (ℤ/2)` is a Segal space (the nerve is strict Segal). -/
theorem isSegalSpace_bz2Top : bz2Top.IsSegalSpace := by
  intro m
  have hb := SSet.IsStrictSegal.segal (X := nerve (SingleObj Z2)) (m + 1)
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_)
    ⟨fun s s' h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => bz2Top_joined _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => bz2Top_joined _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · have he : ∀ i : Fin (m + 1),
        bz2Top.map (mkOfSucc i).op s = bz2Top.map (mkOfSucc i).op s' :=
      fun i => congrFun (congrArg Prod.fst (congrArg Subtype.val h)) i
    refine hb.1 (SSet.Path.ext' fun i => ?_)
    exact he i
  · rintro ⟨⟨e, γ⟩, hγ⟩
    let P : SSet.Path (nerve (SingleObj Z2)) (m + 1) :=
      { vertex := fun _ => nerve_pt _
        arrow := e
        arrow_src := fun _ => nerve_sub _ rfl _ _
        arrow_tgt := fun _ => nerve_sub _ rfl _ _ }
    obtain ⟨s, hs⟩ := hb.2 P
    have hedge : ∀ i : Fin (m + 1), bz2Top.map (mkOfSucc i).op s = e i := fun i => by
      have := congrArg (fun Q : SSet.Path (nerve (SingleObj Z2)) (m + 1) => Q.arrow i) hs
      exact this
    exact ⟨s, Subtype.ext (Prod.ext (funext hedge) (funext fun i =>
      ContinuousMap.ext fun t => nerve_sub _ rfl _ _))⟩

/-- `B(ℤ/2)` (`bz2N 0`) is a 1-fold Segal space. -/
theorem isSegalSpace_bz2N : NFoldSimplicialObject.IsSegalSpace (bz2N 0) := by
  refine ⟨fun p k => ?_, fun p k k' => ?_⟩
  · obtain rfl : p = 0 := Fin.fin_one_eq_zero p
    have e : (fun j : Fin 1 => if j = 0 then 𝟭 SimplexCategoryᵒᵖ else
        (Functor.const (SimplexCategoryᵒᵖ)).obj (k j)) = fun _ => 𝟭 _ := by
      funext j
      rw [Fin.fin_one_eq_zero j, if_pos rfl]
    rw [e]
    exact isSegalSpace_bz2Top
  · obtain rfl : p = 0 := Fin.fin_one_eq_zero p
    exact weq_of_subsingleton _ (nerve_sub _ (by simp)) (nerve_sub _ (by simp)) (nerve_pt _)

/-- The unique object `*` of `B(ℤ/2)`. -/
def star : (bz2N 0).obj fun _ => op ⦋0⦌ := nerve_pt _

/-- `B(ℤ/2)` satisfies (SC_1): its space of objects is a (discrete) point. -/
theorem satisfiesSC_bz2N : SatisfiesSC 0 (bz2N 0) := by
  intro k
  have hs : ∀ a (u v : (globSlice 0 k (bz2N 0)).obj a), u = v := fun a =>
    nerve_sub _ (by simp)
  refine ⟨fun a b φ => ?_, fun a => ?_⟩
  · refine ⟨⟨ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => nerve_pt _, continuous_const⟩),
      ?_, ?_⟩⟩ <;> ext x <;> exact hs _ _ _
  · have : Subsingleton ((globSlice 0 k (bz2N 0)).obj a) := ⟨hs a⟩
    infer_instance

/-- `B(ℤ/2)` is connected at `*`. -/
theorem isConnectedSegalSpace_bz2N : IsConnectedSegalSpace (bz2N 0) star :=
  ⟨isSegalSpace_bz2N, fun _ => weq_of_subsingleton _ (fun _ _ => rfl) (nerve_sub _ rfl)
    PUnit.unit⟩

/-- `B(ℤ/2)` is a monoidal 0-hybrid 1-fold Segal space at `*`. -/
theorem isMonoidalHybridDelooping_bz2N : IsMonoidalHybridDelooping 0 (bz2N 0) star :=
  ⟨⟨isSegalSpace_bz2N, fun p hp => absurd p.isLt (by omega), fun p _ => by
    obtain rfl : p = 0 := Fin.fin_one_eq_zero p
    exact satisfiesSC_bz2N⟩, isConnectedSegalSpace_bz2N⟩

/-- The discrete space `ℤ/2`. -/
abbrev z2Sp : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Z2)

/-- The group `ℤ/2` as a 0-fold Segal space (a discrete space). -/
abbrev z2N : NFoldSimplicialObject 0 DeltaGenerated.{0} := (Functor.const _).obj z2Sp

/-- The loop `(const, g, const) ∈ Hom_{B(ℤ/2)}(*, *)` of a group element `g`. -/
def loopOf (k : Fin 0 → SimplexCategoryᵒᵖ) (g : Z2) : homSpace (bz2N 0) star star k :=
  ⟨(ContinuousMap.const _ (degen (bz2N 0) star k),
    ComposableArrows.mk₁ (X₀ := SingleObj.star Z2) (X₁ := SingleObj.star Z2) g,
    ContinuousMap.const _ (degen (bz2N 0) star k)),
    rfl, nerve_sub _ rfl _ _, nerve_sub _ rfl _ _, rfl⟩

/-- The component `ℤ/2 → Ω_* B(ℤ/2)` at `k`. -/
def loopMap (k : Fin 0 → SimplexCategoryᵒᵖ) : z2N.obj k ⟶ (looping (bz2N 0) star).obj k :=
  TopCat.toDeltaGenerated.map (X := TopCat.discrete.obj Z2)
    (Y := TopCat.of (homSpace (bz2N 0) star star k))
    (TopCat.ofHom (X := TopCat.discrete.obj Z2) ⟨loopOf k, continuous_of_discreteTopology⟩)

/-- The map of 0-fold Segal spaces `ℤ/2 → Ω_* B(ℤ/2)`. -/
def toLooping : z2N ⟶ looping (bz2N 0) star where
  app := loopMap
  naturality k k' φ := by
    obtain rfl : k = k' := funext fun i => i.elim0
    obtain rfl : φ = 𝟙 k := funext fun i => i.elim0
    simp

/-- `ℤ/2 → Ω_* B(ℤ/2)` is a levelwise weak homotopy equivalence. -/
theorem toLooping_weq : levelwiseWeakEquivalences 0 toLooping := by
  intro k
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_)
    ⟨fun g g' h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => nerve_sub _ rfl _ _)
      (Prod.ext ?_ (ContinuousMap.ext fun _ => nerve_sub _ rfl _ _)))
    exact eq_of_joined_discrete _ _ (Joined.map ⟨γ⟩ (f := fun e => e.1.2.1) (by fun_prop))
  · change loopOf k g = loopOf k g' at h
    have := congrArg (fun p : homSpace (bz2N 0) star star k => p.1.2.1.hom) h
    exact this
  · intro p
    refine ⟨p.1.2.1.hom, ?_⟩
    change loopOf k p.1.2.1.hom = p
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => nerve_sub _ rfl _ _)
      (Prod.ext (ComposableArrows.mk₁_hom _) (ContinuousMap.ext fun _ => nerve_sub _ rfl _ _)))

/-- The 1-monoidal structure on the discrete group `ℤ/2` given by its delooping `B(ℤ/2)`, the
discrete nerve of `SingleObj (ℤ/2)` pointed at its object, with `ℤ/2 ≃ Ω_* B(ℤ/2)` in `Ho`
(cf. 3.25 of the source, with `k = 1`: a group is a monoidal space with delooping its
classifying space). -/
noncomputable def kMonoidalStructure_z2 : KMonoidalStructure 1 z2N where
  delooping i := bz2N (0 + i.val)
  basepoint _ := nerve_pt _
  isMonoidal i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isMonoidalHybridDelooping_bz2N
  loopingIso _ := Localization.isoOfHom (levelwiseWeakEquivalences 0).Q
    (levelwiseWeakEquivalences 0) toLooping toLooping_weq
  loopingIsoSucc _ h := absurd h (by omega)

end QT.Witnesses.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal
