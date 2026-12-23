import Canon.Topology.Knot.Khovanov.OrientedComplex
import Canon.Topology.Knot.Khovanov.Basic.Sanity
import Canon.Lemmas.Khovanov.OrientedComplexValues
import Canon.Lemmas.Knot.KinkPlaneDiagram
import Canon.Models.KinkedUnknotCubes

/-!
# Tests for the bigraded complex of an oriented diagram

The labelling of every circle by `v₋` has `q = -k + i + n₊ - n₋`, the differential is that of
the cube, and the crossingless circle has its groups in the bidegrees `(0, 1)` and `(0, -1)`.
The complex of the positive curl is the multiplication `A ⊗ A → A`.
-/

namespace Khovanov.Sanity

open scoped TensorProduct DirectSum
open PlaneDiagram

set_option maxSynthPendingDepth 3

section General

variable {D : PlaneDiagram} {R : Type} [CommRing R] (K : D.KhovanovCube R)

/-- The state with `v₋` on all `k` circles of a smoothing in degree `i` has quantum degree
`-k + i + n₊ - n₋`. -/
theorem tprod_eps_mem_qGrading {i : ℤ} (J : Vertex D.crossingFinset (KhovanovCube.offset D) i) :
    DirectSum.lof R _ (fun J : Vertex D.crossingFinset (KhovanovCube.offset D) i =>
        CubeModule R K.cube.res J.1) J (⨂ₜ[R] _c, DualNumber.eps) ∈
      K.qGrading i (-(Fintype.card (ConnectedComponents (K.cube.res J.1)) : ℤ) + i +
        (Finset.univ.filter fun x => D.crossingUnit x = 1).card -
        (Finset.univ.filter fun x => D.crossingUnit x = -1).card) := by
  refine Submodule.mem_iSup_of_mem J (Submodule.mem_map_of_mem ?_)
  refine Submodule.subset_span ⟨_, fun _ => -1, fun _ => eps_mem_grading_neg_one R, ?_, rfl⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The differential of `C^{*,j}` is that of the whole complex of the cube. -/
theorem coe_orientedComplex_d (i j : ℤ) (v : K.qGrading i j) :
    ((K.orientedComplex j).d i (i + 1) v : ↥(K.qGrading (i + 1) j)).1 =
      (K.cubeComplex.orientedComplex D.crossingUnit).d i (i + 1) v.1 := by
  simp only [KhovanovCube.orientedComplex, CubeComplex.orientedComplex, CochainComplex.of_d]
  rfl

end General

section Circle

variable {R : Type} [CommRing R] [Nontrivial R] (K : raisedCircle.KhovanovCube R)

/-- The circle without crossings has nonzero groups of quantum degree `1` and `-1`. -/
theorem qGrading_raisedCircle_ne_bot :
    K.qGrading 0 1 ≠ ⊥ ∧ K.qGrading 0 (-1) ≠ ⊥ := by
  have : IsEmpty raisedCircle.crossingFinset := ⟨fun x => by
    obtain ⟨_, _, _, _, hs, ht, hne⟩ := (Set.Finite.mem_toFinset _).1 x.2
    exact hne (Prod.ext (hs.trans ht.symm) rfl)⟩
  let J : Vertex raisedCircle.crossingFinset (KhovanovCube.offset raisedCircle) 0 :=
    ⟨fun _ => false, by simp [KhovanovCube.offset, Finset.univ_eq_empty]⟩
  have hcard := Khovanov.card_components_raisedCircle K.cube J.1
  have hmem : ∀ (a : DualNumber R) (d : ℤ), a ∈ grading R d →
      DirectSum.lof R _ (fun J : Vertex raisedCircle.crossingFinset
          (KhovanovCube.offset raisedCircle) 0 => CubeModule R K.cube.res J.1) J
        (⨂ₜ[R] _c, a) ∈ K.qGrading 0 d := fun a d ha => by
    refine Submodule.mem_iSup_of_mem J (Submodule.mem_map_of_mem ?_)
    refine Submodule.subset_span ⟨_, fun _ => d, fun _ => ha, ?_, rfl⟩
    simp [Finset.sum_const, hcard, Finset.univ_eq_empty]
  have key : ∀ (a : DualNumber R) (φ : DualNumber R →ₗ[R] R), φ a = 1 →
      DirectSum.lof R _ (fun J : Vertex raisedCircle.crossingFinset
          (KhovanovCube.offset raisedCircle) 0 => CubeModule R K.cube.res J.1) J
        (⨂ₜ[R] _c, a) ≠ 0 := fun a φ hφ h => by
    have := congrArg (fun v => PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R
      (ConnectedComponents (K.cube.res J.1)) R).compLinearMap fun _ => φ)
      (DirectSum.component R _ _ J v)) h
    simp [hφ] at this
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact key 1 (TrivSqZeroExt.fstHom R R R).toLinearMap (by simp)
      (by simpa [h] using hmem 1 1 (one_mem_grading_one R))
  · exact key DualNumber.eps (TrivSqZeroExt.sndHom R R) (by simp)
      (by simpa [h] using hmem _ (-1) (eps_mem_grading_neg_one R))

end Circle

section Curl

open KinkedUnknotModel

/-- Every crossing of the negative curl is negative. -/
theorem crossingUnit_negKink (x : negKink.crossingFinset) : negKink.crossingUnit x = -1 := by
  have hx : x.1 = ((0 : ℝ), (0 : ℝ)) := by
    have h : x.1 ∈ negKink.crossings := (Set.Finite.mem_toFinset _).1 x.2
    exact (kinkDiagram_crossings 1 one_ne_zero).le h
  refine (crossingUnit_eq_neg_one_iff _ x).1.2 ?_
  rw [hx]
  exact (kinkDiagram_hasSign_iff _ _ _).2 (by simp)

/-- The negative curl has a group in the bidegree `(-1, -3)`: one circle labelled `v₋`, one
negative crossing. -/
theorem exists_qGrading_negKink_ne_bot :
    ∃ K : negKink.KhovanovCube ℤ, K.qGrading (-1) (-3) ≠ ⊥ := by
  obtain ⟨K, h0, -⟩ := exists_khovanovCube_negKink ℤ
  have hn : (Finset.univ.filter fun x => negKink.crossingUnit x = -1).card = 1 := by
    rw [Finset.filter_true_of_mem fun x _ => crossingUnit_negKink x, Finset.card_univ,
      Fintype.card_coe]
    exact (congrArg Finset.card (kinkDiagram_crossingFinset 1 one_ne_zero)).trans
      (Finset.card_singleton _)
  have hp : (Finset.univ.filter fun x => negKink.crossingUnit x = 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rw [crossingUnit_negKink]
    decide
  let J : Vertex negKink.crossingFinset (KhovanovCube.offset negKink) (-1) :=
    ⟨fun _ => false, by
      rw [show KhovanovCube.offset negKink = 1 from congrArg Nat.cast hn]; simp⟩
  have hk : Fintype.card (ConnectedComponents (K.cube.res J.1)) = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact h0 _ fun _ => rfl
  refine ⟨K, fun h => ?_⟩
  have hm := tprod_eps_mem_qGrading K J
  rw [hk, hn, hp] at hm
  norm_num [h] at hm
  have h2 := congrArg (fun v => PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ
    (ConnectedComponents (K.cube.res J.1)) ℤ).compLinearMap fun _ => TrivSqZeroExt.sndHom ℤ ℤ)
    (DirectSum.component ℤ _ _ J v)) hm
  simp at h2

/-- The same group for the drawing `kink 1` of the negative curl. -/
theorem exists_qGrading_kink_ne_bot :
    ∃ K : (kink 1 one_ne_zero).KhovanovCube ℤ, K.qGrading (-1) (-3) ≠ ⊥ :=
  exists_qGrading_negKink_ne_bot

/-- Every crossing of the positive curl is positive. -/
theorem crossingUnit_posKink (x : posKink.crossingFinset) : posKink.crossingUnit x = 1 := by
  have hx : x.1 = ((0 : ℝ), (0 : ℝ)) :=
    (kinkDiagram_crossings (-1) (by norm_num)).le ((Set.Finite.mem_toFinset _).1 x.2)
  rw [crossingUnit, if_neg]
  rw [hx]
  exact fun h => by simpa using (kinkDiagram_hasSign_iff _ _ _).1 h

/-- **The complex of the one-crossing curl** is `m : A ⊗ A → A`, up to the sign of its edge: in
degree `0` there are two circles, in degree `1` there is one, and `d (a ⊗ b) = ± a b`. -/
theorem exists_orientedComplex_posKink (R : Type) [CommRing R] :
    ∃ (K : posKink.KhovanovCube R)
      (J₀ : Vertex posKink.crossingFinset (KhovanovCube.offset posKink) 0)
      (J₁ : Vertex posKink.crossingFinset (KhovanovCube.offset posKink) (0 + 1)) (ε : ℤˣ),
      Nat.card (ConnectedComponents (K.cube.res J₀.1)) = 2 ∧
      Nat.card (ConnectedComponents (K.cube.res J₁.1)) = 1 ∧
      (∀ J, J = J₁) ∧
      ∀ (j : ℤ) (a : ConnectedComponents (K.cube.res J₀.1) → DualNumber R)
        (h : DirectSum.lof R _ (fun J : Vertex posKink.crossingFinset _ 0 =>
          CubeModule R K.cube.res J.1) J₀ (⨂ₜ[R] c, a c) ∈ K.qGrading 0 j),
        ((K.orientedComplex j).d 0 (0 + 1) ⟨_, h⟩ : ↥(K.qGrading (0 + 1) j)).1 =
          (ε : ℤ) • DirectSum.lof R _ (fun J : Vertex posKink.crossingFinset _ (0 + 1) =>
            CubeModule R K.cube.res J.1) J₁ (⨂ₜ[R] _c, ∏ c, a c) := by
  classical
  obtain ⟨K, h0, h1⟩ := exists_khovanovCube_posKink R
  have hoff : KhovanovCube.offset posKink = 0 := by
    simp [KhovanovCube.offset, crossingUnit_posKink]
  have hX : ∀ x : posKink.crossingFinset, x.1 = ((0 : ℝ), (0 : ℝ)) := fun x =>
    (kinkDiagram_crossings (-1) (by norm_num)).le ((Set.Finite.mem_toFinset _).1 x.2)
  let x₀ : posKink.crossingFinset :=
    ⟨(0, 0), (Set.Finite.mem_toFinset _).2
      ((kinkDiagram_crossings (-1) (by norm_num)).ge rfl)⟩
  have hx : ∀ x : posKink.crossingFinset, x = x₀ := fun x => Subtype.ext (hX x)
  let J₀ : Vertex posKink.crossingFinset (KhovanovCube.offset posKink) 0 :=
    ⟨fun _ => false, by simp [hoff]⟩
  let J₁ : Vertex posKink.crossingFinset (KhovanovCube.offset posKink) (0 + 1) :=
    ⟨Function.update J₀.1 x₀ true, Vertex.update_mem J₀ rfl⟩
  have hc0 : Nat.card (ConnectedComponents (K.cube.res J₀.1)) = 2 := h0 _ fun _ => rfl
  have hc1 : Nat.card (ConnectedComponents (K.cube.res J₁.1)) = 1 :=
    h1 _ fun x => by rw [hx x]; exact Function.update_self ..
  have hsub : ∀ k k' : ConnectedComponents (K.cube.res J₁.1), k = k' :=
    (Nat.card_eq_one_iff_unique.1 hc1).1.elim
  refine ⟨K, J₀, J₁, K.cubeComplex.sign J₀.1 x₀, hc0, hc1, fun J => ?_,
    fun j a h => ?_⟩
  · obtain ⟨J, hJ⟩ := J
    refine Subtype.ext (funext fun x => ?_)
    rw [hoff, zero_add, sub_zero, Nat.cast_eq_one] at hJ
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hJ
    have hy' := Finset.mem_filter.1 (hy.ge (Finset.mem_singleton_self y))
    rw [hx x]
    exact (hx y ▸ hy'.2).trans (Function.update_self x₀ true J₀.1).symm
  have hedge : K.edge J₀.1 x₀ rfl (⨂ₜ[R] c, a c) = ⨂ₜ[R] _c, ∏ c, a c := by
    rcases K.isSaddleMapAlong J₀.1 x₀ rfl with ⟨f, -, -, -, he⟩ | ⟨f, σ, -, -, hcard, -⟩
    · rw [he]
      refine (Khovanov.mulAlong_tprod_w R f a).trans (congrArg _ (funext fun k => ?_))
      rw [Finset.filter_true_of_mem fun i _ => hsub (f i) k]
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc0] at hcard
      exact absurd (hc1.symm.trans hcard) (by norm_num)
  rw [coe_orientedComplex_d]
  simp only [CubeComplex.orientedComplex, CochainComplex.of_d]
  show differential R K.edge K.cubeComplex.sign _ 0 _ = _
  rw [differential, DirectSum.toModule_lof, LinearMap.sum_apply,
    Fintype.sum_eq_single x₀ fun x h => absurd (hx x) h, dif_pos rfl]
  rw [← hedge]
  rfl

/-- **The unknot again**: the complex of the one-crossing curl has no cohomology in degree `1`. -/
theorem exists_orientedComplex_posKink_surjective (R : Type) [CommRing R] :
    ∃ K : posKink.KhovanovCube R, ∀ j, Function.Surjective ((K.orientedComplex j).d 0 (0 + 1)) := by
  classical
  obtain ⟨K, J₀, J₁, ε, hc0, hc1, hJ₁, hd⟩ := exists_orientedComplex_posKink R
  obtain ⟨c₁, c₂, hne, hc⟩ := Nat.card_eq_two_iff.1 hc0
  obtain ⟨k₁, hk₁⟩ := Fintype.card_eq_one_iff.1 (Nat.card_eq_fintype_card.symm.trans hc1)
  have huniv : (Finset.univ : Finset (ConnectedComponents (K.cube.res J₀.1))) = {c₁, c₂} := by
    ext c
    have := hc.ge (Set.mem_univ c)
    simpa using this
  refine ⟨K, fun j => ?_⟩
  let d := ((K.orientedComplex j).d 0 (0 + 1)).hom
  suffices h : K.qGrading (0 + 1) j ≤ (LinearMap.range d).map (K.qGrading (0 + 1) j).subtype by
    rintro ⟨v, hv⟩
    obtain ⟨w, ⟨u, rfl⟩, hw⟩ := h hv
    exact ⟨u, Subtype.ext hw⟩
  refine iSup_le fun J => ?_
  rw [hJ₁ J, tensorGrading, Submodule.map_span_le]
  rintro _ ⟨w, p, hw, hp, rfl⟩
  rw [Fintype.sum_eq_single k₁ fun k hk => absurd (hk₁ k) hk] at hp
  let a : ConnectedComponents (K.cube.res J₀.1) → DualNumber R := fun c =>
    if c = c₁ then 1 else w k₁
  have ha : ∏ c, a c = w k₁ := by
    rw [huniv, Finset.prod_pair hne]
    simp [a, hne.symm]
  have hmem : DirectSum.lof R _ (fun J : Vertex posKink.crossingFinset _ 0 =>
      CubeModule R K.cube.res J.1) J₀ (⨂ₜ[R] c, a c) ∈ K.qGrading 0 j := by
    refine Submodule.mem_iSup_of_mem J₀ (Submodule.mem_map_of_mem (Submodule.subset_span
      ⟨a, fun c => if c = c₁ then 1 else p k₁, fun c => ?_, ?_, rfl⟩))
    · by_cases h : c = c₁
      · simpa [a, h] using one_mem_grading_one R
      · simpa [a, h] using hw k₁
    · rw [huniv, Finset.sum_pair hne, if_pos rfl, if_neg hne.symm, hp]
      ring
  have hε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hd' := congrArg ((ε : ℤ) • ·) (hd j a hmem)
  simp only [smul_smul, hε, one_smul, ha] at hd'
  have hw' : (⨂ₜ[R] k, w k) = ⨂ₜ[R] _k, w k₁ := congrArg _ (funext fun k => congrArg w (hk₁ k))
  rw [hw', ← hd']
  exact zsmul_mem (Submodule.mem_map_of_mem (LinearMap.mem_range_self d ⟨_, hmem⟩)) _

end Curl

/-- **Splitting by `q`**: in each homological degree the groups `C^{i,j}(D)` decompose the chain
group as `j` varies. -/
theorem qGrading_isInternal {D : PlaneDiagram} {R : Type} [CommRing R] (K : D.KhovanovCube R)
    (i : ℤ) : DirectSum.IsInternal fun j => K.qGrading i j :=
  K.isInternal_qGrading i

/-- **The unknot**: the crossingless circle has nothing outside the bidegrees `(0, ±1)`. -/
theorem qGrading_raisedCircle_eq_bot {R : Type} [CommRing R] (K : raisedCircle.KhovanovCube R)
    {i j : ℤ} (h : ¬(i = 0 ∧ (j = 1 ∨ j = -1))) : K.qGrading i j = ⊥ :=
  KhovanovCube.qGrading_raisedCircle_eq_bot K h

end Khovanov.Sanity
