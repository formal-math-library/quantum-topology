import Canon.Topology.Covering.Basic
import Canon.Lemmas.FundamentalGroup.InclusionTrivial
import Canon.Lemmas.Covering.DoubleCover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for the local conditions on a space and for covering maps

Locally simply-connected spaces: the neighbourhood-basis form of the condition and its form in
terms of loops, the examples (real normed spaces, the plane, discrete spaces), the rationals as a
space that fails the condition, and the first consequences: local path-connectedness, semilocal
simple connectedness, and inheritance by open subspaces and homeomorphic spaces.

Semilocally simply-connected spaces: the condition in terms of loops and with neighbourhoods
that need not be open, the examples (simply-connected spaces, the circle), a countable product of
circles as a space that fails the condition, and the uniqueness up to homotopy of short paths
from a point.

Surjective covering maps: homeomorphisms, the exponential map onto the circle and products with
a non-empty discrete space as examples; the squaring map of the punctured real line (a covering
map that is not onto), the squaring map of the complex plane (onto, but branched at `0`) and the
projection of `ℝ × Bool` with the discrete topology (onto, but not open) as maps that fail; and
the first consequences: non-empty fibres, the quotient topology on the base.

Double covers: the trivial double cover of a space and the squaring map of the punctured plane
as examples; homeomorphisms, three-sheeted products, the squaring map of the punctured real
line, the exponential map onto the circle and the projection of `ℝ × Bool` with the discrete
topology as maps that fail; and the first consequences: surjectivity, openness, the pair of
points in every fibre and the homeomorphism that exchanges them.
-/

namespace LocallySimplyConnectedSpace

open Topology Metric

section Characterisation

variable {X : Type*} [TopologicalSpace X]

/-- In a locally simply-connected space the simply-connected open sets containing a point form a
basis of its neighbourhood filter. -/
theorem nhds_hasBasis [LocallySimplyConnectedSpace X] (x : X) :
    (𝓝 x).HasBasis (fun s : Set X => IsOpen s ∧ x ∈ s ∧ SimplyConnectedSpace s) id := by
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨V, hVt, hV, hxV⟩ := mem_nhds_iff.1 ht
    obtain ⟨U, hU, hxU, hUV, hsc⟩ := exists_isOpen_simplyConnected_subset x V hV hxV
    exact ⟨U, ⟨hU, hxU, hsc⟩, hUV.trans hVt⟩
  · rintro ⟨U, ⟨hU, hxU, -⟩, hUt⟩
    exact Filter.mem_of_superset (hU.mem_nhds hxU) hUt

/-- The condition is equivalent to its neighbourhood-basis form. -/
theorem iff_nhds_hasBasis :
    LocallySimplyConnectedSpace X ↔
      ∀ x : X, (𝓝 x).HasBasis (fun s : Set X => IsOpen s ∧ x ∈ s ∧ SimplyConnectedSpace s) id := by
  refine ⟨fun _ => nhds_hasBasis, fun h => ⟨fun x V hV hxV => ?_⟩⟩
  obtain ⟨U, ⟨hU, hxU, hsc⟩, hUV⟩ := (h x).mem_iff.1 (hV.mem_nhds hxV)
  exact ⟨U, hU, hxU, hUV, hsc⟩

/-- The condition with simple connectedness spelled out: the small open neighbourhoods are
path connected, and every loop in one of them contracts to its base point inside it. -/
theorem iff_forall_loops :
    LocallySimplyConnectedSpace X ↔
      ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ IsPathConnected U ∧
          ∀ (y : X) (p : Path y y), (∀ t, p t ∈ U) →
            ∃ F : p.Homotopy (Path.refl y), ∀ t, F t ∈ U := by
  constructor
  · intro h x V hV hxV
    obtain ⟨U, hU, hxU, hUV, hsc⟩ := exists_isOpen_simplyConnected_subset x V hV hxV
    have hU' := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 (show IsSimplyConnected U from hsc)
    exact ⟨U, hU, hxU, hUV, hU'.1, hU'.2⟩
  · intro h
    refine ⟨fun x V hV hxV => ?_⟩
    obtain ⟨U, hU, hxU, hUV, hpc, hloops⟩ := h x V hV hxV
    exact ⟨U, hU, hxU, hUV, isSimplyConnected_iff_exists_homotopy_refl_forall_mem.2 ⟨hpc, hloops⟩⟩

/-- Every point of a locally simply-connected space lies in a simply-connected open set. -/
theorem exists_isOpen_simplyConnected [LocallySimplyConnectedSpace X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U := by
  obtain ⟨U, hU, hxU, -, hsc⟩ :=
    exists_isOpen_simplyConnected_subset x Set.univ isOpen_univ trivial
  exact ⟨U, hU, hxU, hsc⟩

end Characterisation

section Examples

/-- A real normed space is locally simply connected: the open balls around a point are convex,
hence contractible. -/
theorem of_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    LocallySimplyConnectedSpace E := by
  refine ⟨fun x V hV hx => ?_⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
  have : ContractibleSpace (ball x r) := Metric.contractibleSpace_ball hr
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hrV, inferInstance⟩

/-- The real line is locally simply connected. -/
theorem real : LocallySimplyConnectedSpace ℝ :=
  of_normedSpace ℝ

/-- The Euclidean plane is locally simply connected. -/
theorem euclideanPlane : LocallySimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) :=
  of_normedSpace _

/-- A discrete space is locally simply connected: the points are open and simply connected. -/
theorem of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    LocallySimplyConnectedSpace X := by
  refine ⟨fun x V _ hx => ?_⟩
  have : Nonempty ({x} : Set X) := ⟨⟨x, rfl⟩⟩
  exact ⟨{x}, isOpen_discrete _, rfl, Set.singleton_subset_iff.2 hx, inferInstance⟩

/-- The two-point discrete space is locally simply connected although it is not simply
connected: the condition is local. -/
theorem bool_and_not_simplyConnected :
    LocallySimplyConnectedSpace Bool ∧ ¬SimplyConnectedSpace Bool := by
  refine ⟨of_discreteTopology Bool, fun h => ?_⟩
  have hc : PreconnectedSpace Bool := inferInstance
  have := (isPreconnected_univ (α := Bool)).subsingleton (Set.mem_univ true) (Set.mem_univ false)
  exact Bool.noConfusion this

end Examples

section NonExample

/-- The rationals are not locally simply connected: a simply-connected open neighbourhood of `0`
would be a connected subset of `ℚ` with more than one point. -/
theorem not_rat : ¬LocallySimplyConnectedSpace ℚ := by
  intro h
  obtain ⟨U, hU, h0, hsc⟩ := exists_isOpen_simplyConnected (0 : ℚ)
  have hconn : IsPreconnected U :=
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected.isPreconnected
  have hsub : U.Subsingleton := hconn.subsingleton
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hqU : q ∈ U := hball (by
    rw [mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hqε)
  have hq : q = 0 := hsub hqU h0
  rw [hq, Rat.cast_zero] at hq0
  exact lt_irrefl _ hq0

end NonExample

section Properties

variable {X : Type*} [TopologicalSpace X]

/-- A locally simply-connected space is locally path connected. -/
theorem locallyPathConnectedSpace [LocallySimplyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x => ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩⟩
  · obtain ⟨V, hVt, hV, hxV⟩ := mem_nhds_iff.1 ht
    obtain ⟨U, hU, hxU, hUV, hsc⟩ := exists_isOpen_simplyConnected_subset x V hV hxV
    exact ⟨U, ⟨hU.mem_nhds hxU, isPathConnected_iff_pathConnectedSpace.2 inferInstance⟩,
      hUV.trans hVt⟩
  · rintro ⟨U, ⟨hU, -⟩, hUt⟩
    exact Filter.mem_of_superset hU hUt

/-- A locally simply-connected space is semilocally simply connected: on a simply-connected
open neighbourhood the fundamental group is trivial, so its image in the fundamental group of the
whole space is trivial. -/
theorem semilocallySimplyConnectedSpace [LocallySimplyConnectedSpace X] :
    SemilocallySimplyConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hxU, hsc⟩ := exists_isOpen_simplyConnected x
  refine ⟨U, hxU, hU, ?_⟩
  ext g
  have hg : g = 1 := Subsingleton.elim _ _
  rw [hg, map_one, map_one]

/-- A space homeomorphic to a locally simply-connected space is locally simply connected. -/
theorem of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    [LocallySimplyConnectedSpace X] : LocallySimplyConnectedSpace Y := by
  refine ⟨fun y V hV hyV => ?_⟩
  obtain ⟨U, hU, hxU, hUV, hsc⟩ := exists_isOpen_simplyConnected_subset (e.symm y) (e ⁻¹' V)
    (hV.preimage e.continuous) (by simpa using hyV)
  refine ⟨e '' U, e.isOpenMap _ hU, ⟨e.symm y, hxU, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hUV hu
  · exact e.isSimplyConnected_image.2 hsc

/-- An open subspace of a locally simply-connected space is locally simply connected. -/
theorem of_isOpen {W : Set X} (hW : IsOpen W) [LocallySimplyConnectedSpace X] :
    LocallySimplyConnectedSpace W := by
  refine ⟨fun x V hV hxV => ?_⟩
  obtain ⟨U, hU, hxU, hUV, hsc⟩ := exists_isOpen_simplyConnected_subset (x : X)
    (Subtype.val '' V) (hW.isOpenMap_subtype_val V hV) ⟨x, hxV, rfl⟩
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := hUV hw
    rwa [← Subtype.ext hvw]
  · have himage : Subtype.val '' (Subtype.val ⁻¹' U : Set W) = U := by
      rw [Subtype.image_preimage_coe]
      exact Set.inter_eq_right.2 fun u hu => by
        obtain ⟨v, -, rfl⟩ := hUV hu
        exact v.2
    have hU' : IsSimplyConnected (Subtype.val '' (Subtype.val ⁻¹' U : Set W)) := by
      rw [himage]
      exact hsc
    exact Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1 hU'

end Properties

end LocallySimplyConnectedSpace

namespace SemilocallySimplyConnectedSpace.Sanity

open Topology

section Characterisation

variable {X : Type*} [TopologicalSpace X]

/-- The homomorphism induced by the inclusion of a subspace `U` sends the class of a loop of `U`
to the class of the same loop read in `X`. -/
theorem map_val_mk {U : Set X} {x : X} (hxU : x ∈ U) (γ : Path (⟨x, hxU⟩ : U) ⟨x, hxU⟩) :
    FundamentalGroup.Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
        (x := ⟨x, hxU⟩) rfl (FundamentalGroup.Concat.mk γ) =
      FundamentalGroup.Concat.mk (γ.map continuous_subtype_val) := by
  change MulOpposite.op (FundamentalGroup.mapOfEq _ _ _) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- The condition in terms of loops: every point `x` lies in an open set `U` such that each loop
at `x` that stays in `U` can be contracted to the constant loop in `X`, by a homotopy that is
allowed to leave `U`. -/
theorem iff_forall_loop_homotopic_refl :
    SemilocallySimplyConnectedSpace X ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  constructor
  · intro h x
    obtain ⟨U, hxU, hU, h1⟩ := h.exists_isOpen_map_eq_one x
    refine ⟨U, hU, hxU, fun γ hγ => ?_⟩
    let γ' : Path (⟨x, hxU⟩ : U) ⟨x, hxU⟩ :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have h2 := DFunLike.congr_fun h1 (FundamentalGroup.Concat.mk γ')
    rw [map_val_mk] at h2
    have h3 : γ'.map continuous_subtype_val = γ := by
      ext t
      rfl
    rw [h3] at h2
    exact Quotient.exact (MulOpposite.op_injective h2)
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, hxU, hloops⟩ := h x
    refine ⟨U, hxU, hU, ?_⟩
    ext g
    induction g using MulOpposite.rec' with
    | _ g =>
      induction g using Quotient.inductionOn with
      | _ γ =>
        change FundamentalGroup.Concat.map _ _ (FundamentalGroup.Concat.mk γ) = 1
        rw [map_val_mk]
        exact congrArg MulOpposite.op (Quotient.sound (hloops _ fun t => (γ t).2))

/-- The neighbourhood in the condition need not be open: it is enough that every point `x` has
a neighbourhood `N` whose inclusion induces the trivial homomorphism `π₁(N, x) → π₁(X, x)`. -/
theorem iff_exists_mem_nhds :
    SemilocallySimplyConnectedSpace X ↔ ∀ x : X, ∃ N ∈ 𝓝 x, ∃ hxN : x ∈ N,
      FundamentalGroup.Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X))
        (x := ⟨x, hxN⟩) rfl = 1 := by
  constructor
  · intro H x
    obtain ⟨U, hxU, hU, h1⟩ := H.exists_isOpen_map_eq_one x
    exact ⟨U, hU.mem_nhds hxU, hxU, h1⟩
  · intro H
    refine ⟨fun x => ?_⟩
    obtain ⟨N, hN, hxN, h1⟩ := H x
    have hxI : x ∈ interior N := mem_interior_iff_mem_nhds.2 hN
    refine ⟨interior N, hxI, isOpen_interior, ?_⟩
    exact (FundamentalGroup.Concat.map_eq_one_iff_mapOfEq_eq_one _ _).2
      (FundamentalGroup.mapOfEq_val_eq_one_of_subset interior_subset hxI
        ((FundamentalGroup.Concat.map_eq_one_iff_mapOfEq_eq_one _ _).1 h1))

/-- The same with the homomorphism of Mathlib's fundamental groups, whose product is taken in
the other order: triviality does not depend on the order. -/
theorem iff_exists_mem_nhds_mapOfEq :
    SemilocallySimplyConnectedSpace X ↔ ∀ x : X, ∃ N ∈ 𝓝 x, ∃ hxN : x ∈ N,
      FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X))
        (x := ⟨x, hxN⟩) rfl = 1 := by
  rw [iff_exists_mem_nhds]
  exact forall_congr' fun x => exists_congr fun N => and_congr_right fun _ =>
    exists_congr fun hxN => FundamentalGroup.Concat.map_eq_one_iff_mapOfEq_eq_one _ _

/-- The use made of the condition in the construction of the universal covering: around each
point `x` there is an open set `U` such that two paths from `x` to a common end point, both
inside `U`, are homotopic in `X`. -/
theorem exists_isOpen_forall_path_homotopic [SemilocallySimplyConnectedSpace X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ (y : X) (γ₁ γ₂ : Path x y),
      (∀ t, γ₁ t ∈ U) → (∀ t, γ₂ t ∈ U) → γ₁.Homotopic γ₂ := by
  obtain ⟨U, hU, hxU, hloops⟩ := iff_forall_loop_homotopic_refl.1 ‹_› x
  refine ⟨U, hU, hxU, fun y γ₁ γ₂ h₁ h₂ => ?_⟩
  have hloop : (γ₁.trans γ₂.symm).Homotopic (Path.refl x) := by
    refine hloops _ fun t => ?_
    rw [Path.trans_apply]
    split_ifs
    · exact h₁ _
    · rw [Path.symm_apply]
      exact h₂ _
  have h1 : (γ₁.trans (γ₂.symm.trans γ₂)).Homotopic γ₂ :=
    ((Path.Homotopy.transAssoc γ₁ γ₂.symm γ₂).symm.trans
      ((hloop.some.hcomp (Path.Homotopy.refl γ₂)).trans (Path.Homotopy.reflTrans γ₂))) |> fun F => ⟨F⟩
  have h2 : (γ₁.trans (γ₂.symm.trans γ₂)).Homotopic γ₁ :=
    ⟨((Path.Homotopy.refl γ₁).hcomp (Path.Homotopy.reflSymmTrans γ₂).symm).trans
      (Path.Homotopy.transRefl γ₁)⟩
  exact h2.symm.trans h1

end Characterisation

section Examples

/-- A simply-connected space is semilocally simply connected: the whole space serves as the
neighbourhood of every point. -/
theorem of_simplyConnectedSpace (X : Type*) [TopologicalSpace X] [SimplyConnectedSpace X] :
    SemilocallySimplyConnectedSpace X :=
  iff_forall_loop_homotopic_refl.2 fun _ =>
    ⟨Set.univ, isOpen_univ, trivial, fun γ _ => SimplyConnectedSpace.paths_homotopic γ _⟩

/-- A contractible space, such as a cone, is semilocally simply connected, whatever its local
structure is. -/
theorem of_contractibleSpace (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    SemilocallySimplyConnectedSpace X :=
  of_simplyConnectedSpace X

/-- The image of a locally simply-connected space under a surjective local homeomorphism is
locally simply connected. -/
theorem locallySimplyConnectedSpace_of_isLocalHomeomorph {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [LocallySimplyConnectedSpace E] {p : E → X} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) : LocallySimplyConnectedSpace X := by
  refine ⟨fun x V hV hxV => ?_⟩
  obtain ⟨e, rfl⟩ := hs x
  obtain ⟨φ, heφ, rfl⟩ := hp e
  obtain ⟨U, hU, heU, hUW, hsc⟩ :=
    LocallySimplyConnectedSpace.exists_isOpen_simplyConnected_subset e (φ.source ∩ φ ⁻¹' V)
      (φ.isOpen_inter_preimage hV) ⟨heφ, hxV⟩
  refine ⟨φ '' U, hp.isOpenMap U hU, ⟨e, heU, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hUW hu).2
  · have hval : Subtype.val '' (Subtype.val ⁻¹' U : Set φ.source) = U := by
      rw [Subtype.image_preimage_coe]
      exact Set.inter_eq_right.2 fun u hu => (hUW hu).1
    have h1 : IsSimplyConnected (Subtype.val ⁻¹' U : Set φ.source) := by
      refine Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
      rw [hval]
      exact hsc
    have h2 := φ.isOpenEmbedding_restrict.isEmbedding.isSimplyConnected_image.2 h1
    have himage : φ.source.domRestrict φ '' (Subtype.val ⁻¹' U : Set φ.source) = φ '' U := by
      conv_rhs => rw [← hval]
      rw [Set.image_image]
      rfl
    rw [himage] at h2
    exact h2

/-- The circle is locally simply connected, being the image of the real line under the
exponential covering. -/
theorem circle_locallySimplyConnectedSpace : LocallySimplyConnectedSpace Circle :=
  have : LocallySimplyConnectedSpace ℝ := LocallySimplyConnectedSpace.of_normedSpace ℝ
  locallySimplyConnectedSpace_of_isLocalHomeomorph Circle.isCoveringMap_exp.isLocalHomeomorph
    Circle.exp_surjective

/-- The circle has a loop at `1` that cannot be contracted. -/
theorem circle_exists_loop_not_homotopic_refl :
    ∃ γ : Path (1 : Circle) 1, ¬γ.Homotopic (Path.refl 1) := by
  let Φ := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩
  let z : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩)
  have hz : z ≠ 1 := by
    intro h
    have h1 := congrArg (fun w => ((Multiplicative.toAdd (MulOpposite.unop w) :
      AddSubgroup.zmultiples (2 * Real.pi)) : ℝ)) h
    simp only [z] at h1
    have : (2 : ℝ) * Real.pi = 0 := by simp at h1
    exact Real.two_pi_pos.ne' this
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (Φ.symm z)
  refine ⟨γ, fun h => hz ?_⟩
  have h1 : Φ.symm z = 1 := by
    rw [← hγ]
    exact Quotient.sound h
  rw [← Φ.apply_symm_apply z, h1, map_one]

/-- The circle is semilocally simply connected, and it is not simply connected: the condition
only asks that small loops contract. -/
theorem circle_and_not_simplyConnected :
    SemilocallySimplyConnectedSpace Circle ∧ ¬SimplyConnectedSpace Circle := by
  refine ⟨?_, fun h => ?_⟩
  · have := circle_locallySimplyConnectedSpace
    exact LocallySimplyConnectedSpace.semilocallySimplyConnectedSpace
  · obtain ⟨γ, hγ⟩ := circle_exists_loop_not_homotopic_refl
    exact hγ (SimplyConnectedSpace.paths_homotopic γ _)

end Examples

section NonExample

/-- A countable product of circles is not semilocally simply connected: every open set around
the point with all coordinates `1` contains a loop that winds once around one of the factors,
and the projection to that factor shows that it cannot be contracted in the product. -/
theorem not_pi_circle : ¬SemilocallySimplyConnectedSpace (ℕ → Circle) := by
  intro h
  obtain ⟨U, hU, h1U, hloops⟩ := iff_forall_loop_homotopic_refl.1 h 1
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU 1 h1U
  obtain ⟨γ, hγ⟩ := circle_exists_loop_not_homotopic_refl
  let N : ℕ := I.sup id + 1
  have hN : ∀ a ∈ I, a ≠ N := fun a ha => by
    have : a ≤ I.sup id := Finset.le_sup (f := id) ha
    omega
  let Γ : Path (1 : ℕ → Circle) 1 :=
    { toFun := fun t => (Pi.mulSingle N (γ t) : ℕ → Circle)
      continuous_toFun := (continuous_mulSingle N).comp γ.continuous
      source' := by simp
      target' := by simp }
  have hΓU : ∀ t, Γ t ∈ U := fun t => hIU fun a ha => by
    change (Pi.mulSingle N (γ t) : ℕ → Circle) a ∈ u a
    rw [Pi.mulSingle_eq_of_ne (hN a ha)]
    exact (hu a ha).2
  have hΓ := (hloops Γ hΓU).map ⟨fun f : ℕ → Circle => f N, continuous_apply N⟩
  refine hγ ?_
  have e1 : Γ.map (continuous_apply N) = γ := by
    refine Path.ext (funext fun t => ?_)
    change (Pi.mulSingle N (γ t) : ℕ → Circle) N = γ t
    rw [Pi.mulSingle_eq_same]
  rw [← e1]
  exact hΓ

end NonExample

end SemilocallySimplyConnectedSpace.Sanity

namespace IsSurjectiveCoveringMap.Sanity

open Set Topology

section Properties

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- Every fibre of a surjective covering map has a point. -/
theorem nonempty_preimage_singleton (h : IsSurjectiveCoveringMap p) (b : B) :
    (p ⁻¹' {b}).Nonempty :=
  h.surjective b

/-- A surjective covering map is a quotient map: the base carries the quotient topology. -/
theorem quotientMap (h : IsSurjectiveCoveringMap p) : IsQuotientMap p :=
  h.isCoveringMap.isQuotientMap h.surjective

/-- A surjective covering map is a local homeomorphism. -/
theorem isLocalHomeomorph (h : IsSurjectiveCoveringMap p) : IsLocalHomeomorph p :=
  h.isCoveringMap.isLocalHomeomorph

end Properties

section Examples

/-- A homeomorphism is a surjective covering map. -/
theorem homeomorph {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (e : E ≃ₜ B) :
    IsSurjectiveCoveringMap e :=
  ⟨e.isCoveringMap_coe, e.surjective⟩

/-- The exponential map of the real line onto the circle is a surjective covering map. -/
theorem circle_exp : IsSurjectiveCoveringMap Circle.exp :=
  ⟨Circle.isCoveringMap_exp, Circle.exp_surjective⟩

/-- The projection of `B × F` onto a non-empty space `B`, with `F` discrete, is a surjective
covering map exactly when `F` is not empty. -/
theorem fst_iff_nonempty (B F : Type*) [TopologicalSpace B] [TopologicalSpace F]
    [DiscreteTopology F] [Nonempty B] :
    IsSurjectiveCoveringMap (Prod.fst : B × F → B) ↔ Nonempty F := by
  constructor
  · intro h
    obtain ⟨x, -⟩ := h.surjective (Classical.arbitrary B)
    exact ⟨x.2⟩
  · rintro ⟨f⟩
    exact ⟨isCoveringMap_fst_of_discreteTopology F, fun b => ⟨(b, f), rfl⟩⟩

end Examples

section NonExamples

/-- The squaring map of the punctured real line is a covering map that is not onto: nothing lies
over `-1`. -/
theorem sq_real_not_surjective :
    IsCoveringMap
        (fun x : {x : ℝ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.2⟩ : {x : ℝ // x ≠ 0})) ∧
      ¬IsSurjectiveCoveringMap
        (fun x : {x : ℝ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.2⟩ : {x : ℝ // x ≠ 0})) := by
  refine ⟨isCoveringMap_npow 2 (by norm_num), fun h => ?_⟩
  obtain ⟨x, hx⟩ := h.surjective ⟨-1, by norm_num⟩
  have hmem : x ∈ (fun x : {x : ℝ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.2⟩ : {x : ℝ // x ≠ 0})) ⁻¹'
      {⟨-1, by norm_num⟩} := hx
  rw [Real.preimage_sq_neg_one] at hmem
  exact hmem

/-- The squaring map of the complex plane is onto, yet it is no surjective covering map: it is
branched at `0`. -/
theorem sq_complex_not_covering :
    Function.Surjective (fun z : ℂ => z ^ 2) ∧ ¬IsSurjectiveCoveringMap (fun z : ℂ => z ^ 2) :=
  ⟨Complex.surjective_sq, fun h => Complex.not_isCoveringMap_sq h.isCoveringMap⟩

/-- Whether a map is a surjective covering map depends on the topology of the total space: for
the discrete topology on `ℝ × Bool` the projection onto the real line is continuous and onto, but
it is not open. -/
theorem fst_bool_discrete_not_covering :
    @Continuous (ℝ × Bool) ℝ ⊥ _ Prod.fst ∧ Function.Surjective (Prod.fst : ℝ × Bool → ℝ) ∧
      ¬@IsSurjectiveCoveringMap (ℝ × Bool) ℝ ⊥ _ Prod.fst :=
  ⟨continuous_bot, fun b => ⟨(b, false), rfl⟩, fun h =>
    not_isOpenMap_fst_bot (@IsCoveringMap.isOpenMap (ℝ × Bool) ℝ ⊥ _ _
      (@IsSurjectiveCoveringMap.isCoveringMap (ℝ × Bool) ℝ ⊥ _ _ h))⟩

end NonExamples

end IsSurjectiveCoveringMap.Sanity

namespace IsDoubleCover.Sanity

open Set Topology

section Properties

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- A double cover is a covering map each of whose fibres is a set of two distinct points. -/
theorem iff_forall_exists_pair :
    IsDoubleCover p ↔ IsCoveringMap p ∧ ∀ b, ∃ x y, x ≠ y ∧ p ⁻¹' {b} = {x, y} := by
  constructor
  · intro h
    refine ⟨h.isCoveringMap, fun b => ?_⟩
    have := h.card_fiber b
    rwa [Nat.card_coe_set_eq, ncard_eq_two] at this
  · rintro ⟨h, h2⟩
    refine ⟨h, fun b => ?_⟩
    rw [Nat.card_coe_set_eq, ncard_eq_two]
    exact h2 b

/-- The fibres of a double cover are finite sets of two points. -/
theorem ncard_preimage_singleton (h : IsDoubleCover p) (b : B) : (p ⁻¹' {b}).ncard = 2 :=
  (Nat.card_coe_set_eq _).symm.trans (h.card_fiber b)

/-- A double cover is onto. -/
theorem surjective (h : IsDoubleCover p) : Function.Surjective p := by
  intro b
  obtain ⟨x, y, -, hxy⟩ := (iff_forall_exists_pair.1 h).2 b
  have hx : x ∈ p ⁻¹' {b} := hxy ▸ mem_insert x {y}
  exact ⟨x, hx⟩

/-- A double cover is a surjective covering map. -/
theorem isSurjectiveCoveringMap (h : IsDoubleCover p) : IsSurjectiveCoveringMap p :=
  ⟨h.isCoveringMap, surjective h⟩

/-- A double cover of a non-empty space is not injective. -/
theorem not_injective [Nonempty B] (h : IsDoubleCover p) : ¬Function.Injective p := by
  intro hinj
  obtain ⟨x, y, hne, hxy⟩ := (iff_forall_exists_pair.1 h).2 (Classical.arbitrary B)
  have hx : x ∈ p ⁻¹' {Classical.arbitrary B} := hxy ▸ mem_insert x {y}
  have hy : y ∈ p ⁻¹' {Classical.arbitrary B} := hxy ▸ mem_insert_of_mem x rfl
  exact hne (hinj (hx.trans hy.symm))

/-- A double cover is an open map. -/
theorem isOpenMap (h : IsDoubleCover p) : IsOpenMap p :=
  h.isCoveringMap.isOpenMap

/-- A double cover is a quotient map: the base carries the quotient topology. -/
theorem isQuotientMap (h : IsDoubleCover p) : IsQuotientMap p :=
  h.isCoveringMap.isQuotientMap (surjective h)

/-- The exchange of the two sheets of a double cover is a homeomorphism of order two. -/
theorem exists_homeomorph_swap (h : IsDoubleCover p) :
    ∃ τ : E ≃ₜ E, (∀ x, p (τ x) = p x) ∧ (∀ x, τ x ≠ x) ∧ ∀ x, τ (τ x) = x :=
  h.isCoveringMap.exists_homeomorph_of_ncard_preimage_eq_two (ncard_preimage_singleton h)

/-- On a double cover exactly one map of the total space over the base has no fixed point: the
map that exchanges the two points of every fibre. -/
theorem existsUnique_swap (h : IsDoubleCover p) :
    ∃! τ : E → E, (∀ x, p (τ x) = p x) ∧ ∀ x, τ x ≠ x := by
  obtain ⟨τ, hτ, hne, -⟩ := exists_homeomorph_swap h
  exact ⟨τ, ⟨hτ, hne⟩, fun τ' h' => funext fun x =>
    Set.eq_of_ne_of_ncard_preimage_eq_two (ncard_preimage_singleton h) (h'.2 x) (h'.1 x) (hne x)
      (hτ x)⟩

/-- A double cover composed with a homeomorphism of total spaces is a double cover. -/
theorem comp_homeomorph (h : IsDoubleCover p) {E' : Type*} [TopologicalSpace E'] (g : E' ≃ₜ E) :
    IsDoubleCover (p ∘ g) := by
  refine ⟨h.isCoveringMap.comp_homeomorph g, fun b => ?_⟩
  rw [← h.card_fiber b]
  exact Nat.card_congr
    { toFun := fun x => ⟨g x, x.2⟩
      invFun := fun y => ⟨g.symm y, by
        have hy : p y = b := y.2
        simpa only [mem_preimage, Function.comp_apply, Homeomorph.apply_symm_apply,
          mem_singleton_iff] using hy⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y) }

/-- A double cover followed by a homeomorphism of the bases is a double cover. -/
theorem homeomorph_comp (h : IsDoubleCover p) {B' : Type*} [TopologicalSpace B'] (g : B ≃ₜ B') :
    IsDoubleCover (g ∘ p) := by
  refine ⟨h.isCoveringMap.homeomorph_comp g, fun b => ?_⟩
  rw [← h.card_fiber (g.symm b)]
  have : (g ∘ p) ⁻¹' {b} = p ⁻¹' {g.symm b} := by
    ext x
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
    exact ⟨fun hx => by rw [← hx, g.symm_apply_apply], fun hx => by rw [hx, g.apply_symm_apply]⟩
  rw [this]

end Properties

section Examples

/-- The projection of `B × F` onto a non-empty space `B`, with `F` discrete, is a double cover
exactly when `F` has two points. -/
theorem fst_iff (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] [DiscreteTopology F]
    [Nonempty B] : IsDoubleCover (Prod.fst : B × F → B) ↔ Nat.card F = 2 := by
  constructor
  · intro h
    rw [← h.card_fiber (Classical.arbitrary B), natCard_preimage_fst_singleton]
  · intro h
    exact ⟨isCoveringMap_fst_of_discreteTopology F, fun b => by
      rw [natCard_preimage_fst_singleton, h]⟩

/-- The trivial double cover: two copies of a space. -/
theorem fst_bool (B : Type*) [TopologicalSpace B] : IsDoubleCover (Prod.fst : B × Bool → B) :=
  ⟨isCoveringMap_fst_of_discreteTopology Bool, fun b => by
    rw [natCard_preimage_fst_singleton, Nat.card_eq_fintype_card, Fintype.card_bool]⟩

/-- Three copies of a non-empty space do not form a double cover. -/
theorem not_fst_fin_three (B : Type*) [TopologicalSpace B] [Nonempty B] :
    ¬IsDoubleCover (Prod.fst : B × Fin 3 → B) := by
  rw [fst_iff, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- The squaring map of the punctured complex plane is a double cover: a connected one, the
Riemann surface of the square root. -/
theorem sq_complex :
    IsDoubleCover
      (fun z : {z : ℂ // z ≠ 0} => (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℂ // z ≠ 0})) :=
  ⟨isCoveringMap_npow 2 (by norm_num), Complex.natCard_preimage_sq⟩

end Examples

section NonExamples

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A homeomorphism onto a non-empty space is a covering map with one sheet, not a double
cover. -/
theorem not_homeomorph [Nonempty B] (e : E ≃ₜ B) : ¬IsDoubleCover e := by
  intro h
  have h1 := natCard_preimage_singleton_of_bijective e.bijective (Classical.arbitrary B)
  have h2 := h.card_fiber (Classical.arbitrary B)
  omega

/-- The identity of the real line is not a double cover. -/
theorem not_id_real : ¬IsDoubleCover (id : ℝ → ℝ) :=
  not_homeomorph (Homeomorph.refl ℝ)

/-- The squaring map of the punctured real line is a covering map and every non-empty fibre has
two points, yet it is not a double cover: it is not onto. -/
theorem not_sq_real :
    IsCoveringMap
        (fun x : {x : ℝ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.2⟩ : {x : ℝ // x ≠ 0})) ∧
      (∀ x : {x : ℝ // x ≠ 0}, Nat.card
        ((fun x : {x : ℝ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.2⟩ : {x : ℝ // x ≠ 0})) ⁻¹'
          {⟨(x : ℝ) ^ 2, pow_ne_zero 2 x.2⟩}) = 2) ∧
      ¬IsDoubleCover
        (fun x : {x : ℝ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.2⟩ : {x : ℝ // x ≠ 0})) := by
  refine ⟨isCoveringMap_npow 2 (by norm_num), natCard_preimage_sq_sq two_ne_zero, fun h => ?_⟩
  have := h.card_fiber ⟨-1, by norm_num⟩
  rw [Real.preimage_sq_neg_one, Nat.card_coe_set_eq, ncard_empty] at this
  exact absurd this (by norm_num)

/-- The exponential map of the real line onto the circle is a covering map with infinite fibres,
not a double cover. -/
theorem not_circle_exp : IsCoveringMap Circle.exp ∧ ¬IsDoubleCover Circle.exp := by
  refine ⟨Circle.isCoveringMap_exp, fun h => ?_⟩
  have h1 := Circle.natCard_preimage_exp 1
  have h2 := h.card_fiber 1
  omega

/-- Whether a map is a double cover depends on the topology of the total space: for the discrete
topology on `ℝ × Bool` the projection onto the real line, a double cover for the product topology,
is still continuous with two points in every fibre, but it is not open. -/
theorem not_fst_bool_discrete :
    @Continuous (ℝ × Bool) ℝ ⊥ _ Prod.fst ∧
      (∀ b : ℝ, Nat.card ((Prod.fst : ℝ × Bool → ℝ) ⁻¹' {b}) = 2) ∧
      ¬@IsDoubleCover (ℝ × Bool) ℝ ⊥ _ Prod.fst := by
  refine ⟨continuous_bot, fun b => ?_, fun h => ?_⟩
  · rw [natCard_preimage_fst_singleton, Nat.card_eq_fintype_card, Fintype.card_bool]
  · exact not_isOpenMap_fst_bot (@IsCoveringMap.isOpenMap (ℝ × Bool) ℝ ⊥ _ _
      (@IsDoubleCover.isCoveringMap (ℝ × Bool) ℝ ⊥ _ _ h))

end NonExamples

end IsDoubleCover.Sanity
