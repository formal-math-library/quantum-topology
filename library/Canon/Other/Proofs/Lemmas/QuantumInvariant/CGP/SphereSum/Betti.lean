import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Crossing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalBetti
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RemovedBalls
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The first Betti number across a sphere

A sum of two connected triples along a sphere has the sum of their first Betti numbers, and a
self-sum of a connected triple has one more, for the loop through the sphere.

## Main results

* `Canon.ColouredTriple.IsSphereSum.toNat_bettiNumber_eq`
* `Canon.ColouredTriple.IsSelfSum.toNat_bettiNumber_eq`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma isOpen_collarShell : IsOpen collarShell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma two_lt_norm_sphereTurn {v : E3} (hv : v ∈ collarShell) :
    2 < ‖sphereTurn v‖ ↔ ‖v‖ < 2 := by
  have h0 : 0 < ‖v‖ := zero_lt_one.trans hv.1
  rw [norm_sphereTurn, lt_div_iff₀ h0]
  constructor <;> intro h <;> linarith

private lemma isOpen_image_of_isLocalHomeomorphOn {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] {e : A → B} {U O : Set A} (he : IsLocalHomeomorphOn e U) (hO : IsOpen O)
    (hOU : O ⊆ U) : IsOpen (e '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← he.map_nhds_eq (hOU hp)]
  exact Filter.image_mem_map (hO.mem_nhds hp)

/-- A map injective on an open set and open there is a homeomorphism onto the image. -/
private def imageHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {e : A → B}
    {U : Set A} (hU : IsOpen U) (he : IsLocalHomeomorphOn e U) (hi : InjOn e U) :
    U ≃ₜ e '' U :=
  have hemb : IsOpenEmbedding (U.domRestrict e) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 he.continuousOn) (injOn_iff_injective.1 hi)
      fun O hO ↦ by
        rw [show U.domRestrict e '' O = e '' (Subtype.val '' O) from (image_image e _ O).symm]
        exact isOpen_image_of_isLocalHomeomorphOn he (hU.isOpenMap_subtype_val O hO)
          (Subtype.coe_image_subset U O)
  hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict e U))

private lemma rank_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    Module.rank ℤ (ReducedHomology A 1) = Module.rank ℤ (ReducedHomology B 1) :=
  (reducedEquivOfHomotopyEquiv e.toHomotopyEquiv 1).toIntLinearEquiv.rank_eq

private lemma subsingleton_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (k : ℕ) [Subsingleton (ReducedHomology A k)] :
    Subsingleton (ReducedHomology B k) :=
  (reducedEquivOfHomotopyEquiv e.toHomotopyEquiv k).symm.injective.subsingleton

/-- The collar less its sphere: two shells. -/
private lemma splitShell :
    Nonempty (ReducedHomology ↥{v : E3 | v ∈ collarShell ∧ ‖v‖ ≠ 2} 0 ≃+ ℤ) ∧
      Subsingleton (ReducedHomology ↥{v : E3 | v ∈ collarShell ∧ ‖v‖ ≠ 2} 1) := by
  set S := {v : E3 | v ∈ collarShell ∧ ‖v‖ ≠ 2} with hS
  have hi : ∀ v : S, ‖(v : E3)‖ < 2 ↔ ¬ 2 < ‖(v : E3)‖ := fun v ↦
    ⟨fun h ↦ not_lt.2 h.le, fun h ↦ lt_of_le_of_ne (not_lt.1 h) v.2.2⟩
  let U : Set S := {v | 2 < ‖(v : E3)‖}
  let V : Set S := {v | ‖(v : E3)‖ < 2}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hc : U ∪ V = univ := eq_univ_of_forall fun v ↦
    (em (2 < ‖(v : E3)‖)).imp id (hi v).2
  let cU : roundShell 2 4 ≃ₜ U :=
    { toFun := fun v ↦ ⟨⟨v, ⟨one_lt_two.trans v.2.1, v.2.2⟩, v.2.1.ne'⟩, v.2.1⟩
      invFun := fun v ↦ ⟨v.1.1, v.2, v.1.2.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let cV : roundShell 1 2 ≃ₜ V :=
    { toFun := fun v ↦ ⟨⟨v, ⟨v.2.1, v.2.2.trans (by norm_num)⟩, v.2.2.ne⟩, v.2.2⟩
      invFun := fun v ↦ ⟨v.1.1, v.1.2.1.1, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  constructor
  · have pU : PathConnectedSpace U :=
      have := isPathConnected_iff_pathConnectedSpace.1
        (isPathConnected_roundShell (a := 2) (b := 4) zero_le_two (by norm_num))
      cU.surjective.pathConnectedSpace cU.continuous
    have pV : PathConnectedSpace V :=
      have := isPathConnected_iff_pathConnectedSpace.1
        (isPathConnected_roundShell (a := 1) (b := 2) zero_le_one one_lt_two)
      cV.surjective.pathConnectedSpace cV.continuous
    obtain ⟨u⟩ := pU.nonempty
    obtain ⟨v⟩ := pV.nonempty
    let c : C(S, Bool) := ⟨fun p ↦ decide (2 < ‖(p : E3)‖), by
      refine continuous_discrete_rng.2 fun b ↦ ?_
      cases b
      · convert hV using 1
        ext p
        simpa [V] using (hi p).symm
      · convert hU using 1
        ext p
        simp [U]⟩
    refine nonempty_reducedHomology_zero_equiv_int c (fun b ↦ if b then u.1 else v.1) ?_ fun p ↦ ?_
    · intro b
      cases b
      · exact decide_eq_false ((hi _).1 v.2)
      · exact decide_eq_true u.2
    · by_cases hp : 2 < ‖(p : E3)‖
      · have := (PathConnectedSpace.joined (⟨p, hp⟩ : U) u).map continuous_subtype_val
        simpa [c, hp] using this
      · have := (PathConnectedSpace.joined (⟨p, (hi p).2 hp⟩ : V) v).map continuous_subtype_val
        simpa [c, hp] using this
  · have : IsEmpty ↥(U ∩ V) := ⟨fun p ↦ (hi p.1).1 p.2.2 p.2.1⟩
    have := subsingleton_reducedHomology_of_isEmpty (X := ↥(U ∩ V)) (n := 0)
    have := subsingleton_reducedHomology_shell (a := 2) (b := 4) zero_le_two (by norm_num)
      (k := 1) (by norm_num)
    have := subsingleton_reducedHomology_shell (a := 1) (b := 2) zero_le_one one_lt_two
      (k := 1) (by norm_num)
    have := subsingleton_congr cU 1
    have := subsingleton_congr cV 1
    exact subsingleton_reducedHomology_of_cover hU hV hc

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X Y Y₁ Y₂ : ColouredTriple r}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

private lemma finite_first (X : ColouredTriple r) :
    Module.rank ℤ (ReducedHomology X.manifold.carrier 1) < Cardinal.aleph0 ∧
      (bettiNumber ℚ 1 X.manifold.carrier).toNat =
        Cardinal.toNat (Module.rank ℤ (ReducedHomology X.manifold.carrier 1)) := by
  have := addGroup_fg_singularHomology_one
    (hasConvexNhds_of_modelWithCorners (𝓡 3) (M := X.manifold.carrier))
  have : Module.Finite ℤ (ReducedHomology X.manifold.carrier 1) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_of_surjective
      (f := (reducedHomologyEquiv X.manifold.carrier 0).symm.toAddMonoidHom)
      (reducedHomologyEquiv X.manifold.carrier 0).symm.surjective)
  refine ⟨Module.rank_lt_aleph0 ℤ _, ?_⟩
  rw [toNat_bettiNumber_rat, (reducedHomologyEquiv X.manifold.carrier 0).toIntLinearEquiv.rank_eq]
  rfl

private lemma subsingleton_zero (X : ColouredTriple r) (h : ConnectedSpace X.manifold.carrier) :
    Subsingleton (ReducedHomology X.manifold.carrier 0) :=
  have : LocallyPathConnectedSpace X.manifold.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.manifold.carrier
  have : PathConnectedSpace X.manifold.carrier := pathConnectedSpace_iff_connectedSpace.2 h
  subsingleton_reducedHomology_zero

namespace IsBallChart

variable {φ : E3 → Y.manifold.carrier} (h : Y.IsBallChart φ)
include h

lemma isOpenEmbedding : IsOpenEmbedding φ :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous
    h.injective h.isLocalDiffeomorph.isOpenMap

private lemma isOpenEmbedding_ball : IsOpenEmbedding fun v : ↥(ball (0 : E3) 4) ↦ φ v :=
  h.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal

private lemma isClosed_ball (a : ℝ) : IsClosed (φ '' closedBall 0 a) :=
  ((isCompact_closedBall _ _).image h.isOpenEmbedding.continuous).isClosed

omit h in
private lemma image_subtype {a : ℝ} (ha : a < 4) :
    (fun v : ↥(ball (0 : E3) 4) ↦ φ v) '' {v | ‖(v : E3)‖ ≤ a} = φ '' closedBall 0 a :=
  Subset.antisymm
    (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      exact ⟨⟨v, mem_ball_zero_iff.2 (hv.trans_lt ha)⟩, hv, rfl⟩)

private lemma rank_compl {a : ℝ} (ha : 0 ≤ a) (ha' : a < 4) :
    Module.rank ℤ (ReducedHomology ↥(φ '' closedBall 0 a)ᶜ 1) =
      Module.rank ℤ (ReducedHomology Y.manifold.carrier 1) := by
  rw [← image_subtype ha']
  exact rank_reducedHomology_one_compl_closedBall h.isOpenEmbedding_ball ha ha'

private lemma subsingleton_compl (hY : ConnectedSpace Y.manifold.carrier) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a < 4) : Subsingleton (ReducedHomology ↥(φ '' closedBall 0 a)ᶜ 0) := by
  have := subsingleton_zero Y hY
  rw [← image_subtype ha']
  exact subsingleton_reducedHomology_zero_compl_closedBall h.isOpenEmbedding_ball ha ha'

/-- A second ball, off the first, may be taken out as well. -/
private lemma compl_union {φ' : E3 → Y.manifold.carrier} (h' : Y.IsBallChart φ')
    (hd : Disjoint (φ '' closedBall 0 4) (φ' '' closedBall 0 4))
    (hY : ConnectedSpace Y.manifold.carrier) :
    Module.rank ℤ (ReducedHomology ↥(φ '' closedBall 0 2 ∪ φ' '' closedBall 0 2)ᶜ 1) =
        Module.rank ℤ (ReducedHomology Y.manifold.carrier 1) ∧
      Subsingleton (ReducedHomology ↥(φ '' closedBall 0 2 ∪ φ' '' closedBall 0 2)ᶜ 0) := by
  set U : Set Y.manifold.carrier := (φ '' closedBall 0 2)ᶜ with hUdef
  have hU : IsOpen U := (h.isClosed_ball 2).isOpen_compl
  let ψ : ↥(ball (0 : E3) 4) → U := fun v ↦ ⟨φ' v, fun hm ↦ disjoint_left.1 hd
    (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
    (mem_image_of_mem φ' (ball_subset_closedBall v.2))⟩
  have hψ : IsOpenEmbedding ψ := by
    refine ⟨IsEmbedding.codRestrict h'.isOpenEmbedding_ball.isEmbedding U _, ?_⟩
    have := h'.isOpenEmbedding_ball.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ U)))
    convert this using 1
    ext p
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩
  have hval : Subtype.val '' (ψ '' {v | ‖(v : E3)‖ ≤ 2})ᶜ =
      (φ '' closedBall 0 2 ∪ φ' '' closedBall 0 2)ᶜ := by
    rw [Set.compl_union, ← image_subtype (φ := φ') (a := 2) (by norm_num)]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, fun ⟨v, hv, hvq⟩ ↦ hq ⟨v, hv, Subtype.ext hvq⟩⟩
    · rintro ⟨hp, hp'⟩
      exact ⟨⟨p, hp⟩, fun ⟨v, hv, hvq⟩ ↦ hp' ⟨v, hv, congrArg Subtype.val hvq⟩, rfl⟩
  let e := (IsEmbedding.subtypeVal.homeomorphImage (ψ '' {v | ‖(v : E3)‖ ≤ 2})ᶜ).trans
    (Homeomorph.setCongr hval)
  have : T2Space U := inferInstance
  refine ⟨?_, ?_⟩
  · rw [← rank_congr e, rank_reducedHomology_one_compl_closedBall hψ (by norm_num) (by norm_num)]
    exact h.rank_compl (by norm_num) (by norm_num)
  · have := h.subsingleton_compl hY (a := 2) (by norm_num) (by norm_num)
    have := subsingleton_reducedHomology_zero_compl_closedBall hψ (a := 2) (by norm_num)
      (by norm_num)
    exact subsingleton_congr e 0

end IsBallChart

/-- **The first Betti number of a sum along a sphere.** -/
theorem IsSphereSum.toNat_bettiNumber_eq {φ₁ : E3 → Y₁.manifold.carrier}
    {φ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
    {e₂ : Y₂.manifold.carrier → X.manifold.carrier} (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) :
    (bettiNumber ℚ 1 X.manifold.carrier).toNat =
      (bettiNumber ℚ 1 Y₁.manifold.carrier).toNat +
        (bettiNumber ℚ 1 Y₂.manifold.carrier).toNat := by
  have hU₁ := (h.chart₁.isClosed_ball 1).isOpen_compl
  have hU₂ := (h.chart₂.isClosed_ball 1).isOpen_compl
  have he₁ : IsLocalHomeomorphOn e₁ (φ₁ '' closedBall 0 1)ᶜ :=
    IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
      fun p ↦ h.exterior₁.isLocalDiffeomorphAt p.1 p.2
  have he₂ : IsLocalHomeomorphOn e₂ (φ₂ '' closedBall 0 1)ᶜ :=
    IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
      fun p ↦ h.exterior₂.isLocalDiffeomorphAt p.1 p.2
  have hshell : φ₁ '' collarShell ⊆ (φ₁ '' closedBall 0 1)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hm
    exact not_le.2 hv.1 (mem_closedBall_zero_iff.1 (h.chart₁.injective.mem_set_image.1 hm))
  have hcap : e₁ '' (φ₁ '' collarShell) =
      e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∩ e₂ '' (φ₂ '' closedBall 0 1)ᶜ := by
    refine Subset.antisymm (subset_inter (image_mono hshell) ?_) h.overlap
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨φ₂ (sphereTurn v), fun hm ↦ not_le.2 (sphereTurn_mem_collarShell hv).1
      (mem_closedBall_zero_iff.1 (h.chart₂.injective.mem_set_image.1 hm)), (h.turn v hv).symm⟩
  have hopen : IsOpen (φ₁ '' collarShell) := h.chart₁.isOpenEmbedding.isOpenMap _
    isOpen_collarShell
  let c : roundShell 1 4 ≃ₜ ↥(e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∩ e₂ '' (φ₂ '' closedBall 0 1)ᶜ) :=
    ((h.chart₁.isOpenEmbedding.isEmbedding.homeomorphImage collarShell).trans
      (imageHomeomorph hopen (he₁.mono hshell) (h.injOn₁.mono hshell))).trans
      (Homeomorph.setCongr hcap)
  have := subsingleton_reducedHomology_shell (a := 1) (b := 4) zero_le_one (by norm_num)
    (k := 0) (by norm_num)
  have := subsingleton_reducedHomology_shell (a := 1) (b := 4) zero_le_one (by norm_num)
    (k := 1) (by norm_num)
  have := subsingleton_congr c 0
  have := subsingleton_congr c 1
  have key := rank_reducedHomology_one_eq_add (isOpen_image_of_isLocalHomeomorphOn he₁ hU₁ le_rfl)
    (isOpen_image_of_isLocalHomeomorphOn he₂ hU₂ le_rfl) h.cover
  rw [← rank_congr (imageHomeomorph hU₁ he₁ h.injOn₁),
    ← rank_congr (imageHomeomorph hU₂ he₂ h.injOn₂), h.chart₁.rank_compl zero_le_one (by norm_num),
    h.chart₂.rank_compl zero_le_one (by norm_num)] at key
  rw [(finite_first X).2, (finite_first Y₁).2, (finite_first Y₂).2, key,
    Cardinal.toNat_add (finite_first Y₁).1 (finite_first Y₂).1]

/-- **The first Betti number of a self-sum along a sphere.** -/
theorem IsSelfSum.toNat_bettiNumber_eq {φ₁ φ₂ : E3 → Y.manifold.carrier}
    {e : Y.manifold.carrier → X.manifold.carrier} (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hY : ConnectedSpace Y.manifold.carrier) :
    (bettiNumber ℚ 1 X.manifold.carrier).toNat =
      (bettiNumber ℚ 1 Y.manifold.carrier).toNat + 1 := by
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 with hB
  set U := (φ₁ '' closedBall 0 2 ∪ φ₂ '' closedBall 0 2)ᶜ with hUdef
  set W := φ₁ '' collarShell with hWdef
  have he : IsLocalHomeomorphOn e Bᶜ := IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3)
    (J := 𝓡 3) (n := ∞) fun p ↦ h.exterior.isLocalDiffeomorphAt p.1 p.2
  have hUB : U ⊆ Bᶜ := compl_subset_compl.2 (union_subset_union
    (image_mono (closedBall_subset_closedBall one_le_two))
    (image_mono (closedBall_subset_closedBall one_le_two)))
  have h₁ : ∀ v : E3, ‖v‖ ≤ 4 → φ₁ v ∈ φ₁ '' closedBall 0 4 :=
    fun v hv ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv)
  have h₂ : ∀ v : E3, ‖v‖ ≤ 4 → φ₂ v ∈ φ₂ '' closedBall 0 4 :=
    fun v hv ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv)
  have hne : ∀ v w : E3, ‖v‖ ≤ 4 → ‖w‖ ≤ 4 → φ₁ v ≠ φ₂ w := fun v w hv hw e ↦
    disjoint_left.1 h.disjoint (h₁ v hv) (e ▸ h₂ w hw)
  have hmem₁ : ∀ v ∈ collarShell, φ₁ v ∈ U ↔ 2 < ‖v‖ := fun v hv ↦ by
    refine ⟨fun hU ↦ not_le.1 fun hle ↦ hU (Or.inl ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩),
      fun hlt ↦ ?_⟩
    rintro (⟨w, hw, hwv⟩ | ⟨w, hw, hwv⟩)
    · rw [h.chart₁.injective hwv] at hw
      exact not_le.2 hlt (mem_closedBall_zero_iff.1 hw)
    · exact hne v w hv.2.le ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) hwv.symm
  have hmem₂ : ∀ v ∈ collarShell, φ₂ v ∈ U ↔ 2 < ‖v‖ := fun v hv ↦ by
    refine ⟨fun hU ↦ not_le.1 fun hle ↦ hU (Or.inr ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩),
      fun hlt ↦ ?_⟩
    rintro (⟨w, hw, hwv⟩ | ⟨w, hw, hwv⟩)
    · exact hne w v ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) hv.2.le hwv
    · rw [h.chart₂.injective hwv] at hw
      exact not_le.2 hlt (mem_closedBall_zero_iff.1 hw)
  have hWB : W ⊆ Bᶜ := by
    rintro _ ⟨v, hv, rfl⟩ (⟨w, hw, hwv⟩ | ⟨w, hw, hwv⟩)
    · rw [h.chart₁.injective hwv] at hw
      exact not_le.2 hv.1 (mem_closedBall_zero_iff.1 hw)
    · exact hne v w hv.2.le ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) hwv.symm
  have hUo : IsOpen U := ((h.chart₁.isClosed_ball 2).union (h.chart₂.isClosed_ball 2)).isOpen_compl
  have hWo : IsOpen W := h.chart₁.isOpenEmbedding.isOpenMap _
    isOpen_collarShell
  have hUinj : InjOn e U := fun p hp q hq hpq ↦ by
    rcases h.eq_iff p (hUB hp) q (hUB hq) hpq with h' | ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h'
    · exact absurd ((two_lt_norm_sphereTurn hv).1 ((hmem₂ _ (sphereTurn_mem_collarShell hv)).1 hq))
        (not_lt.2 ((hmem₁ v hv).1 hp).le)
    · exact absurd ((two_lt_norm_sphereTurn hv).1 ((hmem₂ _ (sphereTurn_mem_collarShell hv)).1 hp))
        (not_lt.2 ((hmem₁ v hv).1 hq).le)
  have hWinj : InjOn e W := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    rcases h.eq_iff _ (hWB ⟨v, hv, rfl⟩) _ (hWB ⟨w, hw, rfl⟩) hvw with h' |
      ⟨u, hu, ⟨-, hq⟩ | ⟨-, hp⟩⟩
    · exact h'
    · exact absurd hq (hne w _ hw.2.le (sphereTurn_mem_collarShell hu).2.le)
    · exact absurd hp (hne v _ hv.2.le (sphereTurn_mem_collarShell hu).2.le)
  have hcover : e '' U ∪ e '' W = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨p, hp, rfl⟩ : y ∈ e '' Bᶜ := h.surjective ▸ mem_univ y
    by_cases hpU : p ∈ U
    · exact Or.inl (mem_image_of_mem e hpU)
    rcases not_notMem.1 hpU with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    all_goals rw [mem_closedBall_zero_iff] at hv
    · refine Or.inr (mem_image_of_mem e (mem_image_of_mem φ₁ ⟨not_le.1 fun hle ↦
        hp (Or.inl ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩), hv.trans_lt (by norm_num)⟩))
    · have hvs : v ∈ collarShell := ⟨not_le.1 fun hle ↦
        hp (Or.inr ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩), hv.trans_lt (by norm_num)⟩
      have ht := sphereTurn_mem_collarShell hvs
      refine Or.inr ⟨φ₁ (sphereTurn v), mem_image_of_mem φ₁ ht, ?_⟩
      rw [h.turn _ ht, sphereTurn_sphereTurn]
  -- the two pieces meet in the collar less the sphere
  set S : Set E3 := {v | v ∈ collarShell ∧ ‖v‖ ≠ 2} with hS
  have hSW : φ₁ '' S ⊆ W := image_mono fun v hv ↦ hv.1
  have hcap : e '' (φ₁ '' S) = e '' U ∩ e '' W := by
    refine Subset.antisymm (subset_inter ?_ (image_mono hSW)) ?_
    · rintro _ ⟨_, ⟨v, ⟨hv, hv2⟩, rfl⟩, rfl⟩
      rcases lt_or_gt_of_ne hv2 with hlt | hgt
      · exact ⟨φ₂ (sphereTurn v), (hmem₂ _ (sphereTurn_mem_collarShell hv)).2
          ((two_lt_norm_sphereTurn hv).2 hlt), (h.turn v hv).symm⟩
      · exact mem_image_of_mem e ((hmem₁ v hv).2 hgt)
    · rintro _ ⟨⟨p, hp, rfl⟩, q, ⟨v, hv, rfl⟩, hq⟩
      refine ⟨φ₁ v, mem_image_of_mem φ₁ ⟨hv, ?_⟩, hq⟩
      rcases h.eq_iff _ (hWB ⟨v, hv, rfl⟩) p (hUB hp) hq with rfl | ⟨w, hw, ⟨hvw, rfl⟩ | ⟨-, hv'⟩⟩
      · exact ((hmem₁ v hv).1 hp).ne'
      · rw [h.chart₁.injective hvw]
        exact ((two_lt_norm_sphereTurn hw).1
          ((hmem₂ _ (sphereTurn_mem_collarShell hw)).1 hp)).ne
      · exact absurd hv' (hne v _ hv.2.le (sphereTurn_mem_collarShell hw).2.le)
  have hSo : IsOpen S :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm
      continuous_const)).inter (isOpen_ne_fun continuous_norm continuous_const)
  let c : S ≃ₜ ↥(e '' U ∩ e '' W) :=
    ((h.chart₁.isOpenEmbedding.isEmbedding.homeomorphImage S).trans
      (imageHomeomorph (h.chart₁.isOpenEmbedding.isOpenMap _ hSo) (he.mono (hSW.trans hWB))
        (hWinj.mono hSW))).trans (Homeomorph.setCongr hcap)
  obtain ⟨hS0, hS1⟩ := splitShell
  have := subsingleton_congr c 1
  obtain ⟨hr, hU0⟩ := h.chart₁.compl_union h.chart₂ h.disjoint hY
  have := subsingleton_congr (imageHomeomorph hUo (he.mono hUB) hUinj) 0
  have := subsingleton_reducedHomology_shell (a := 1) (b := 4) zero_le_one (by norm_num)
    (k := 0) (by norm_num)
  have := subsingleton_reducedHomology_shell (a := 1) (b := 4) zero_le_one (by norm_num)
    (k := 1) (by norm_num)
  let w : roundShell 1 4 ≃ₜ e '' W :=
    (h.chart₁.isOpenEmbedding.isEmbedding.homeomorphImage collarShell).trans
      (imageHomeomorph hWo (he.mono hWB) hWinj)
  have := subsingleton_congr w 0
  have := subsingleton_congr w 1
  have key := rank_reducedHomology_one_eq_add_add
    (isOpen_image_of_isLocalHomeomorphOn he hUo hUB)
    (isOpen_image_of_isLocalHomeomorphOn he hWo hWB) hcover
  obtain ⟨z⟩ := hS0
  rw [← rank_congr (imageHomeomorph hUo (he.mono hUB) hUinj), hr,
    rank_subsingleton' ℤ (ReducedHomology ↥(e '' W) 1), add_zero,
    ((reducedEquivOfHomotopyEquiv c.toHomotopyEquiv 0).symm.trans z).toIntLinearEquiv.rank_eq,
    Module.rank_self] at key
  rw [(finite_first X).2, (finite_first Y).2, key,
    Cardinal.toNat_add (finite_first Y).1 Cardinal.one_lt_aleph0, map_one]

end ColouredTriple

end Canon

end
