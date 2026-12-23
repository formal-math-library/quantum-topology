import Canon.Topology.Category.DeltaGenerated
import Canon.Topology.Category.DeltaGenerated.ModelCategory
import Canon.Lemmas.Topology.DeltaGeneratedCircle
import Canon.Lemmas.Topology.HomotopyGroupTrivial

/-!
# Tests for the Quillen model structure on delta-generated spaces

The weak homotopy equivalences, the Serre fibrations and the cofibrations of delta-generated
spaces are the three classes of a model structure. The tests below state this, with the lifting
and factorization properties that it carries, and describe each class.

* Weak homotopy equivalences have the two-out-of-three property, contain the isomorphisms,
  induce bijections of path components and of fundamental groups. The maps between a point and
  `ℝⁿ` are weak homotopy equivalences. The map from the empty space to a point, the map from two
  points to one, and the map from the circle to a point are not.
* Serre fibrations are the maps that lift against the inclusions `Iⁿ × {0} → Iⁿ × I`. Every map
  to a point is one, and so is the projection of the plane onto the line. The inclusion of a
  point into the line is not, and neither is a map to the line from the disjoint union of a point
  and the line. A Serre fibration that is a weak homotopy equivalence is surjective.
* Cofibrations are the retracts of relative cell complexes built from the boundary inclusions
  `∂Iⁿ → Iⁿ`. These inclusions are cofibrations, and so is the map from the empty space to a
  point. Every cofibration is injective, so the map from two points to one is not a cofibration.
-/

namespace DeltaGenerated

universe u

open CategoryTheory HomotopicalAlgebra MorphismProperty Topology Topology.Homotopy unitInterval
open DeltaGeneratedQuillen

section ModelStructure

/-- The weak homotopy equivalences, the Serre fibrations and the cofibrations are the weak
equivalences, the fibrations and the cofibrations of a model structure on the category of
delta-generated spaces. -/
theorem exists_modelCategory :
    ∃ M : ModelCategory DeltaGenerated.{u},
      M.categoryWithWeakEquivalences.weakEquivalences = weakHomotopyEquivalences ∧
        M.categoryWithFibrations.fibrations = serreFibrations ∧
          M.categoryWithCofibrations.cofibrations = DeltaGenerated.cofibrations :=
  ⟨modelCategoryQuillen.instModelCategory, rfl, rfl, rfl⟩

/-- Every map of delta-generated spaces factors as a cofibration followed by a Serre fibration
that is a weak homotopy equivalence. -/
theorem exists_cofibrations_fac {X Y : DeltaGenerated.{u}} (f : X ⟶ Y) :
    ∃ (Z : DeltaGenerated.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      DeltaGenerated.cofibrations i ∧ weakHomotopyEquivalences p ∧ serreFibrations p ∧
        i ≫ p = f := by
  open modelCategoryQuillen in
  obtain ⟨F⟩ := HasFactorization.nonempty_mapFactorizationData
    (W₁ := HomotopicalAlgebra.cofibrations DeltaGenerated.{u})
    (W₂ := trivialFibrations DeltaGenerated.{u}) f
  exact ⟨F.Z, F.i, F.p, F.hi, F.hp.2, F.hp.1, F.fac⟩

/-- Every map of delta-generated spaces factors as a cofibration that is a weak homotopy
equivalence followed by a Serre fibration. -/
theorem exists_serreFibrations_fac {X Y : DeltaGenerated.{u}} (f : X ⟶ Y) :
    ∃ (Z : DeltaGenerated.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      DeltaGenerated.cofibrations i ∧ weakHomotopyEquivalences i ∧ serreFibrations p ∧
        i ≫ p = f := by
  open modelCategoryQuillen in
  obtain ⟨F⟩ := HasFactorization.nonempty_mapFactorizationData
    (W₁ := trivialCofibrations DeltaGenerated.{u})
    (W₂ := HomotopicalAlgebra.fibrations DeltaGenerated.{u}) f
  exact ⟨F.Z, F.i, F.p, F.hi.1, F.hi.2, F.hp, F.fac⟩

/-- The cofibrations that are weak homotopy equivalences are exactly the maps with the left
lifting property against all Serre fibrations. -/
theorem cofibrations_inf_weakHomotopyEquivalences_eq_llp :
    DeltaGenerated.cofibrations.{u} ⊓ weakHomotopyEquivalences = serreFibrations.llp := by
  open modelCategoryQuillen in
  exact (IsWeakFactorizationSystem.llp (W₁ := trivialCofibrations DeltaGenerated.{u})
    (W₂ := HomotopicalAlgebra.fibrations DeltaGenerated.{u})).symm

end ModelStructure

section WeakHomotopyEquivalences

/-- Weak homotopy equivalences have the two-out-of-three property. -/
theorem weakHomotopyEquivalences_hasTwoOutOfThreeProperty :
    weakHomotopyEquivalences.{u}.HasTwoOutOfThreeProperty :=
  h5

/-- Isomorphisms of delta-generated spaces are weak homotopy equivalences. -/
theorem isomorphisms_le_weakHomotopyEquivalences :
    isomorphisms DeltaGenerated.{u} ≤ weakHomotopyEquivalences :=
  p1_weq_iso

/-- A weak homotopy equivalence reflects path components: two points whose images are joined by
a path are joined by a path. -/
theorem joined_of_weakHomotopyEquivalences {X Y : DeltaGenerated.{u}} {f : X ⟶ Y}
    (hf : weakHomotopyEquivalences f) {x x' : X} (h : Joined (f.hom.hom x) (f.hom.hom x')) :
    Joined x x' :=
  Quotient.exact (hf.1.1 (Quotient.sound h : ZerothHomotopy.mk (f.hom.hom x) = .mk (f.hom.hom x')))

/-- A weak homotopy equivalence meets every path component of its target. -/
theorem exists_joined_of_weakHomotopyEquivalences {X Y : DeltaGenerated.{u}} {f : X ⟶ Y}
    (hf : weakHomotopyEquivalences f) (y : Y) : ∃ x : X, Joined (f.hom.hom x) y := by
  obtain ⟨a, ha⟩ := hf.1.2 (ZerothHomotopy.mk y)
  induction a using ZerothHomotopy.rec with
  | mk x => exact ⟨x, Quotient.exact ha⟩

/-- A weak homotopy equivalence induces a bijection of fundamental groups at every base point. -/
theorem nonempty_fundamentalGroup_equiv_of_weakHomotopyEquivalences {X Y : DeltaGenerated.{u}}
    {f : X ⟶ Y} (hf : weakHomotopyEquivalences f) (x : X) :
    Nonempty (FundamentalGroup X x ≃ FundamentalGroup Y (f.hom.hom x)) :=
  ⟨HomotopyGroup.pi1EquivFundamentalGroup.symm.trans
    ((Equiv.ofBijective _ (hf.2 1 x)).trans HomotopyGroup.pi1EquivFundamentalGroup)⟩

/-- Every map from the point `ℝ⁰` to `ℝⁿ` is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_point_to_euclidean (n : ℕ)
    (f : DeltaGenerated.of (Fin 0 → ℝ) ⟶ DeltaGenerated.of (Fin n → ℝ)) :
    weakHomotopyEquivalences f := by
  have h0 := ZerothHomotopy.subsingleton_of_pathConnectedSpace (Fin 0 → ℝ)
  have hn := ZerothHomotopy.subsingleton_of_pathConnectedSpace (Fin n → ℝ)
  refine ⟨⟨fun a b _ => Subsingleton.elim a b,
    fun b => ⟨ZerothHomotopy.mk 0, Subsingleton.elim _ b⟩⟩, fun k x => ?_⟩
  have hk0 := HomotopyGroup.subsingleton_of_module (Fin k) x
  have hkn := HomotopyGroup.subsingleton_of_module (Fin k) (f.hom.hom x)
  exact ⟨fun a b _ => hk0.elim a b, fun b => ⟨default, hkn.elim _ b⟩⟩

/-- Every map from `ℝⁿ` to the point `ℝ⁰` is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_euclidean_to_point (n : ℕ)
    (f : DeltaGenerated.of (Fin n → ℝ) ⟶ DeltaGenerated.of (Fin 0 → ℝ)) :
    weakHomotopyEquivalences f := by
  have h0 := ZerothHomotopy.subsingleton_of_pathConnectedSpace (Fin 0 → ℝ)
  have hn := ZerothHomotopy.subsingleton_of_pathConnectedSpace (Fin n → ℝ)
  refine ⟨⟨fun a b _ => Subsingleton.elim a b,
    fun b => ⟨ZerothHomotopy.mk 0, Subsingleton.elim _ b⟩⟩, fun k x => ?_⟩
  have hk0 := HomotopyGroup.subsingleton_of_module (Fin k) x
  have hkn := HomotopyGroup.subsingleton_of_module (Fin k) (f.hom.hom x)
  exact ⟨fun a b _ => hk0.elim a b, fun b => ⟨default, hkn.elim _ b⟩⟩

/-- No map from an empty space to a nonempty space is a weak homotopy equivalence. -/
theorem not_weakHomotopyEquivalences_of_isEmpty {X Y : DeltaGenerated.{u}} [IsEmpty X]
    [Nonempty Y] (f : X ⟶ Y) : ¬ weakHomotopyEquivalences f := fun hf => by
  obtain ⟨x, -⟩ := exists_joined_of_weakHomotopyEquivalences hf (Classical.arbitrary Y)
  exact isEmptyElim x

/-- A map from a disjoint union that sends a point of each summand into the same path component
is not a weak homotopy equivalence. -/
theorem not_weakHomotopyEquivalences_of_sum {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [DeltaGeneratedSpace A] [DeltaGeneratedSpace B] {Y : DeltaGenerated.{u}}
    (f : DeltaGenerated.of (A ⊕ B) ⟶ Y) (a : A) (b : B)
    (h : Joined (f.hom.hom (Sum.inl a)) (f.hom.hom (Sum.inr b))) :
    ¬ weakHomotopyEquivalences f := fun hf =>
  not_joined_inl_inr a b (joined_of_weakHomotopyEquivalences hf h)

/-- The map from two points to one point is not a weak homotopy equivalence. -/
theorem not_weakHomotopyEquivalences_two_points
    (f : DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1}) ⟶ DeltaGenerated.of PUnit.{1}) :
    ¬ weakHomotopyEquivalences f :=
  not_weakHomotopyEquivalences_of_sum f PUnit.unit PUnit.unit (Joined.refl _)

/-- No map from the circle to a space with at most one point is a weak homotopy equivalence,
although it is a bijection on path components: the fundamental group of the circle is infinite. -/
theorem not_weakHomotopyEquivalences_circle {Y : DeltaGenerated.{0}} [Subsingleton Y]
    (f : DeltaGenerated.of Circle ⟶ Y) : ¬ weakHomotopyEquivalences f := fun hf => by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_equiv_of_weakHomotopyEquivalences hf (1 : Circle)
  have hY : Subsingleton (FundamentalGroup Y (f.hom.hom (1 : Circle))) :=
    have := HomotopyGroup.subsingleton_of_subsingleton (Fin 1) (f.hom.hom (1 : Circle))
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  have hC : Subsingleton (FundamentalGroup Circle 1) := e.subsingleton
  have := Circle.infinite_fundamentalGroup 1
  exact not_finite (FundamentalGroup Circle 1)

end WeakHomotopyEquivalences

section SerreFibrations

/-- The Serre fibrations are the maps with the right lifting property against the inclusions
`Iⁿ × {0} → Iⁿ × I` of a cube as the bottom face of the next cube. -/
theorem serreFibrations_eq_rlp : serreFibrations.{u} = Jgen.{u}.rlp :=
  h1.symm

/-- The identity of a delta-generated space is a Serre fibration. -/
theorem serreFibrations_id (X : DeltaGenerated.{u}) : serreFibrations (𝟙 X) :=
  fun _ _ H hH => ⟨H, fun c => hH c, rfl⟩

/-- Isomorphisms of delta-generated spaces are Serre fibrations. -/
theorem isomorphisms_le_serreFibrations : isomorphisms DeltaGenerated.{u} ≤ serreFibrations := by
  rw [serreFibrations_eq_rlp]
  exact isomorphisms_le_of_containsIdentities _

/-- Serre fibrations are stable under composition. -/
theorem serreFibrations_isStableUnderComposition :
    serreFibrations.{u}.IsStableUnderComposition := by
  rw [serreFibrations_eq_rlp]
  infer_instance

/-- Serre fibrations are stable under base change. -/
theorem serreFibrations_isStableUnderBaseChange :
    serreFibrations.{u}.IsStableUnderBaseChange := by
  rw [serreFibrations_eq_rlp]
  infer_instance

/-- Every map to a space with at most one point is a Serre fibration: every delta-generated
space is fibrant. -/
theorem serreFibrations_of_subsingleton {X Y : DeltaGenerated.{u}} [Subsingleton Y] (p : X ⟶ Y) :
    serreFibrations p :=
  fun _ g _ _ => ⟨g.comp ContinuousMap.fst, fun _ => rfl,
    ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Every map from an empty space is a Serre fibration: a Serre fibration need not be
surjective. -/
theorem serreFibrations_of_isEmpty {X Y : DeltaGenerated.{u}} [IsEmpty X] (p : X ⟶ Y) :
    serreFibrations p :=
  fun _ g _ _ => isEmptyElim (g fun _ => 0)

/-- The projection of the plane `ℝ²` onto the line `ℝ¹`, the first coordinate, is a Serre
fibration. -/
theorem serreFibrations_plane_to_line
    (p : DeltaGenerated.of (Fin 2 → ℝ) ⟶ DeltaGenerated.of (Fin 1 → ℝ))
    (hp : ∀ x : Fin 2 → ℝ, p.hom.hom x 0 = x 0) : serreFibrations p := by
  intro n g H hH
  have hg : Continuous fun z : (I^(Fin n)) × I => (g z.1 : Fin 2 → ℝ) 1 :=
    (continuous_apply 1).comp (g.continuous.comp continuous_fst)
  have hH' : Continuous fun z : (I^(Fin n)) × I => (H z : Fin 1 → ℝ) 0 :=
    (continuous_apply 0).comp H.continuous
  refine ⟨⟨fun z => ![(H z : Fin 1 → ℝ) 0, (g z.1 : Fin 2 → ℝ) 1], ?_⟩, fun c => ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    fin_cases i
    · exact hH'
    · exact hg
  · funext i
    fin_cases i
    · exact (congrFun (hH c) 0).trans (hp (g c))
    · rfl
  · refine ContinuousMap.ext fun z => funext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    exact hp _

/-- No map from the point `ℝ⁰` to the line `ℝ¹` is a Serre fibration: a path that leaves the
image point has no lift. -/
theorem not_serreFibrations_point_to_line
    (p : DeltaGenerated.of (Fin 0 → ℝ) ⟶ DeltaGenerated.of (Fin 1 → ℝ)) :
    ¬ serreFibrations p := by
  intro hp
  obtain ⟨G, -, hG⟩ := hp 0 (ContinuousMap.const _ (0 : Fin 0 → ℝ))
    ⟨fun z => fun _ => (p.hom.hom (0 : Fin 0 → ℝ) : Fin 1 → ℝ) 0 + (z.2 : ℝ),
      continuous_pi fun _ => continuous_const.add (continuous_subtype_val.comp continuous_snd)⟩
    (fun c => by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp)
  have h1 := congrFun (DFunLike.congr_fun hG ((fun _ => 0 : I^(Fin 0)), (1 : I))) 0
  have h2 : G ((fun _ => 0 : I^(Fin 0)), (1 : I)) = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, h2, Set.Icc.coe_one] at h1
  linarith

/-- No map to the line `ℝ¹` from the disjoint union of the point `ℝ⁰` and the line is a Serre
fibration: a path that leaves the image of the isolated point cannot be lifted starting from that
point, even when it can be lifted starting elsewhere. -/
theorem not_serreFibrations_point_sum_line
    (p : DeltaGenerated.of ((Fin 0 → ℝ) ⊕ (Fin 1 → ℝ)) ⟶ DeltaGenerated.of (Fin 1 → ℝ)) :
    ¬ serreFibrations p := by
  intro hp
  set a : (Fin 0 → ℝ) ⊕ (Fin 1 → ℝ) := Sum.inl 0 with ha
  obtain ⟨G, hG0, hG⟩ := hp 0 (ContinuousMap.const _ a)
    ⟨fun z => fun _ => (p.hom.hom a : Fin 1 → ℝ) 0 + (z.2 : ℝ),
      continuous_pi fun _ => continuous_const.add (continuous_subtype_val.comp continuous_snd)⟩
    (fun c => by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp)
  let c0 : I^(Fin 0) := fun _ => 0
  have hjoin : Joined a (G (c0, 1)) :=
    ⟨{ toFun := fun t => G (c0, t)
       continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
       source' := hG0 c0
       target' := rfl }⟩
  have h2 : G (c0, 1) = a := by
    rcases hb : G (c0, 1) with x | y
    · rw [ha, Subsingleton.elim x 0]
    · rw [hb] at hjoin
      exact absurd hjoin (not_joined_inl_inr _ _)
  have h1 := congrFun (DFunLike.congr_fun hG (c0, (1 : I))) 0
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, h2, Set.Icc.coe_one] at h1
  linarith

/-- A Serre fibration that is a weak homotopy equivalence is surjective. -/
theorem surjective_of_weakHomotopyEquivalences_of_serreFibrations {X Y : DeltaGenerated.{u}}
    {p : X ⟶ Y} (hw : weakHomotopyEquivalences p) (hs : serreFibrations p) :
    Function.Surjective p.hom.hom := by
  have h : Igen.{u}.rlp = weakHomotopyEquivalences ⊓ serreFibrations := h2
  exact surjective_of_igen_rlp (h ▸ ⟨hw, hs⟩)

end SerreFibrations

section Cofibrations

/-- The cofibrations are the retracts of the relative cell complexes built from the boundary
inclusions `∂Iⁿ → Iⁿ`: the retracts of transfinite compositions of pushouts of coproducts of
these inclusions. -/
theorem cofibrations_eq_retracts :
    DeltaGenerated.cofibrations.{u} =
      (transfiniteCompositions.{u} (coproducts.{u} Igen.{u}).pushouts).retracts := by
  have h : Igen.{u}.rlp = weakHomotopyEquivalences ⊓ serreFibrations := h2
  have := hasSmallObjectArgument_Igen.{u}
  rw [← llp_rlp_of_hasSmallObjectArgument, h]
  rfl

/-- The boundary inclusion `∂Iⁿ → Iⁿ` of a cube is a cofibration. -/
theorem cofibrations_bdryIncl (n : ℕ) : DeltaGenerated.cofibrations (bdryIncl.{u} n) := by
  have h : Igen.{u}.rlp = weakHomotopyEquivalences ⊓ serreFibrations := h2
  have h' : DeltaGenerated.cofibrations.{u} = Igen.{u}.rlp.llp := by rw [h]; rfl
  rw [h']
  exact le_llp_rlp _ _ (ofHoms.mk n)

/-- Isomorphisms of delta-generated spaces are cofibrations. -/
theorem isomorphisms_le_cofibrations :
    isomorphisms DeltaGenerated.{u} ≤ DeltaGenerated.cofibrations := by
  change isomorphisms DeltaGenerated.{u} ≤ (weakHomotopyEquivalences ⊓ serreFibrations).llp
  exact isomorphisms_le_of_containsIdentities _

/-- Cofibrations are stable under composition. -/
theorem cofibrations_isStableUnderComposition :
    DeltaGenerated.cofibrations.{u}.IsStableUnderComposition :=
  inferInstanceAs (weakHomotopyEquivalences.{u} ⊓ serreFibrations).llp.IsStableUnderComposition

/-- Cofibrations are stable under cobase change. -/
theorem cofibrations_isStableUnderCobaseChange :
    DeltaGenerated.cofibrations.{u}.IsStableUnderCobaseChange :=
  inferInstanceAs (weakHomotopyEquivalences.{u} ⊓ serreFibrations).llp.IsStableUnderCobaseChange

/-- Every map from an empty space to a one-point space is a cofibration. -/
theorem cofibrations_of_isEmpty_of_unique {A B : DeltaGenerated.{u}} [IsEmpty A] [Unique B]
    (i : A ⟶ B) : DeltaGenerated.cofibrations i := by
  intro X Y p hp
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨x, hx⟩ := surjective_of_weakHomotopyEquivalences_of_serreFibrations hp.1 hp.2
    (b.hom.hom default)
  refine ⟨⟨{ l := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ x))
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · exact ObjectProperty.hom_ext _ (TopCat.ext fun a => isEmptyElim a)
  · refine ObjectProperty.hom_ext _ (TopCat.ext fun y => ?_)
    rw [Subsingleton.elim y default]
    exact hx

/-- Every cofibration of delta-generated spaces is injective. -/
theorem injective_of_cofibrations {A B : DeltaGenerated.{u}} {i : A ⟶ B}
    (hi : DeltaGenerated.cofibrations i) : Function.Injective i.hom.hom := by
  rw [cofibrations_eq_retracts] at hi
  obtain ⟨A', B', j, r, hj⟩ := hi
  have hinj : Function.Injective j.hom.hom := (c1_cellMaps _ hj).1.injective
  intro a a' haa'
  have hw : ∀ z, j.hom.hom (r.i.left.hom.hom z) = r.i.right.hom.hom (i.hom.hom z) := fun z =>
    congrArg (fun φ : A ⟶ B' => φ.hom.hom z) r.i_w
  have h1 : r.i.left.hom.hom a = r.i.left.hom.hom a' := hinj (by rw [hw, hw, haa'])
  have hr : ∀ z, r.r.left.hom.hom (r.i.left.hom.hom z) = z := fun z =>
    congrArg (fun φ : A ⟶ A => φ.hom.hom z) r.retract_left
  rw [← hr a, ← hr a', h1]

/-- A map out of a disjoint union of two nonempty spaces to a space with at most one point is
not a cofibration: the map from two points to one point is not a cofibration. -/
theorem not_cofibrations_of_sum {C D : Type u} [TopologicalSpace C] [TopologicalSpace D]
    [DeltaGeneratedSpace C] [DeltaGeneratedSpace D] [Nonempty C] [Nonempty D]
    {Y : DeltaGenerated.{u}} [Subsingleton Y] (i : DeltaGenerated.of (C ⊕ D) ⟶ Y) :
    ¬ DeltaGenerated.cofibrations i := fun hi =>
  Sum.inl_ne_inr (injective_of_cofibrations hi
    (Subsingleton.elim (i.hom.hom (Sum.inl (Classical.arbitrary C)))
      (i.hom.hom (Sum.inr (Classical.arbitrary D)))))

end Cofibrations

end DeltaGenerated
