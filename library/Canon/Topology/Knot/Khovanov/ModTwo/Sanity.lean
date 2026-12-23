import Canon.Topology.Knot.Khovanov.ModTwo
import Canon.QT.Witnesses.Topology.Knot.Khovanov.Deformation

open CategoryTheory Limits
open scoped TensorProduct

namespace Khovanov.ModTwoSanity

open Khovanov Khovanov.PlaneDiagram Khovanov.PlaneDiagram.CubeOfResolutions
open QT.Witnesses.Topology.Knot.Khovanov.Deformation

/-- The ring map `ℤ[c] → ZMod 2`, `c ↦ 0`, written inline in `khF2`. -/
noncomputable abbrev toF2 : GroundRing →+* ZMod 2 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) fun _ => (0 : ZMod 2)

/-- The degree-`j` part of `E(C̄^i(D))` in the body of `khF2`: the span of the image of
`C̄^i_j(D)` under the unit. -/
noncomputable abbrev degPart {D : PlaneDiagram} (Q : D.CubeOfResolutions) (i j : ℤ) :
    Submodule (ZMod 2) ((ModuleCat.extendScalars toF2).obj (Q.shiftedCubeComplex.X i)) :=
  Submodule.span (ZMod 2) (((ModuleCat.extendRestrictScalarsAdj toF2).unit.app
    (Q.shiftedCubeComplex.X i)).hom '' (Q.shiftedGrading i j : Set (Q.shiftedCubeComplex.X i)))

/-- An element of `ℤ[c]` of degree `k ≠ 0` has constant term `0`, so it dies at `c = 0`. -/
theorem toF2_eq_zero {r : GroundRing} {k : ℤ} (hr : r ∈ GroundRing.grading k) (hk : k ≠ 0) :
    toF2 r = 0 := by
  have h0 : MvPolynomial.coeff 0 r = 0 :=
    (show MvPolynomial.IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ)) r k from hr).coeff_eq_zero 0
      (by rw [map_zero]; exact hk.symm)
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval_zero',
    MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_eq, h0, map_zero]

/-- Extension of scalars of the zero module is zero. -/
theorem subsingleton_extendScalars (M : ModuleCat.{0} GroundRing) [Subsingleton M] :
    Subsingleton ((ModuleCat.extendScalars toF2).obj M) := by
  have key (z : (ModuleCat.extendScalars toF2).obj M) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]; rfl
    | add x y hx hy => rw [hx, hy]; exact add_zero (0 : (ModuleCat.extendScalars toF2).obj M)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- `C̄^i(D) = 0` when no resolution has `i + n₋` one-smoothings. -/
theorem subsingleton_X {D : PlaneDiagram} (Q : D.CubeOfResolutions) (i : ℤ)
    (h : ∀ L : Finset D.crossingFinset, (L.card : ℤ) ≠ i + D.numNeg) :
    Subsingleton (Q.shiftedCubeComplex.X i) := by
  have hz : IsZero (Q.shiftedCubeComplex.X i) := by
    show IsZero (⨁ fun L : {L : Finset D.crossingFinset // (L.card : ℤ) = i + D.numNeg} =>
      Q.signedCube.obj L.1)
    exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun L => absurd L.2 (h L.1))
  exact (ModuleCat.isZero_iff_subsingleton).1 hz

/-- `Kh^{i,j}_{F₂} = 0` when `C̄^i(D) = 0`. -/
theorem finrank_khF2_eq_zero {D : PlaneDiagram} (Q : D.CubeOfResolutions) (i j : ℤ)
    [Subsingleton (Q.shiftedCubeComplex.X i)] : Module.finrank (ZMod 2) (Q.khF2 i j) = 0 := by
  have := subsingleton_extendScalars (Q.shiftedCubeComplex.X i)
  have : Subsingleton (Q.khF2 i j) := by
    unfold khF2
    dsimp only
    refine ⟨fun a b => ?_⟩
    obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective _ b
    exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))
  exact Module.finrank_zero_of_subsingleton

/-- With `C̄^{i±1}(D) = 0` the differentials vanish and `Kh^{i,j}_{F₂}` is the degree-`j` part. -/
theorem finrank_khF2_eq_degPart {D : PlaneDiagram} (Q : D.CubeOfResolutions) (i j : ℤ)
    [Subsingleton (Q.shiftedCubeComplex.X (i + 1))] [Subsingleton (Q.shiftedCubeComplex.X (i - 1))] :
    Module.finrank (ZMod 2) (Q.khF2 i j) = Module.finrank (ZMod 2) (degPart Q i j) := by
  have := subsingleton_extendScalars (Q.shiftedCubeComplex.X (i + 1))
  have := subsingleton_extendScalars (Q.shiftedCubeComplex.X (i - 1))
  unfold khF2
  dsimp only
  refine LinearEquiv.finrank_eq ((Submodule.quotEquivOfEqBot _ ?_).trans (LinearEquiv.ofEq _ _ ?_))
  · refine eq_bot_iff.2 fun z hz => ?_
    obtain ⟨x, -, hx⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
    rw [Subsingleton.elim x 0, map_zero] at hx
    exact (Submodule.mem_bot _).2 (Submodule.coe_eq_zero.1 hx.symm)
  · exact inf_eq_left.2 fun x _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _)

/-- Every crossing has sign `+1` or `-1` (transversality), so `|crossings| ≤ n₊ + n₋`. -/
theorem card_crossingFinset_le (D : PlaneDiagram) :
    D.crossingFinset.card ≤ D.numPos + D.numNeg := by
  classical
  unfold PlaneDiagram.numPos PlaneDiagram.numNeg
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := (Set.Finite.mem_toFinset D.finite).1 hx
  have hh : (D.toFun i s).2 ≠ (D.toFun j t).2 := fun h => hne (Prod.ext (hs.trans ht.symm) h)
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases lt_or_gt_of_ne hh with hlt | hlt
  · have hc : D.IsCrossing x j t i s := ⟨ht, hs, hlt⟩
    rcases lt_or_gt_of_ne (D.transverse j i t s (ht.trans hs.symm) (Ne.symm hne)) with hd | hd
    · exact Or.inr ⟨hx, j, t, i, s, hc, sign_neg hd⟩
    · exact Or.inl ⟨hx, j, t, i, s, hc, sign_pos hd⟩
  · have hc : D.IsCrossing x i s j t := ⟨hs, ht, hlt⟩
    rcases lt_or_gt_of_ne (D.transverse i j s t (hs.trans ht.symm) hne) with hd | hd
    · exact Or.inr ⟨hx, i, s, j, t, hc, sign_neg hd⟩
    · exact Or.inl ⟨hx, i, s, j, t, hc, sign_pos hd⟩

/-- The vertices of `C̄^0` of the round unknot (one: the empty resolution). -/
abbrev Vtx : Type :=
  {L : Finset roundUnknot.crossingFinset // (L.card : ℤ) = 0 + roundUnknot.numNeg}

/-- The one vertex of `C̄^0` of the round unknot. -/
def vtx : Vtx := ⟨∅, by simp [roundUnknot_numNeg]⟩

/-- The round unknot has one vertex in degree `0`. -/
instance instSubsingletonVtx : Subsingleton Vtx :=
  ⟨fun _ _ => Subtype.ext ((Finset.eq_empty_of_isEmpty _).trans (Finset.eq_empty_of_isEmpty _).symm)⟩

/-- `A → C̄^0(O)`, the inclusion of the one summand. -/
noncomputable abbrev incl : DualNumber GroundRing →ₗ[GroundRing] roundCube.shiftedCubeComplex.X 0 :=
  (biproduct.ι (fun L : Vtx => roundCube.signedCube.obj L.1) vtx).hom

/-- `C̄^0(O) → A`, the projection to the one summand. -/
noncomputable abbrev proj : roundCube.shiftedCubeComplex.X 0 →ₗ[GroundRing] DualNumber GroundRing :=
  (biproduct.π (fun L : Vtx => roundCube.signedCube.obj L.1) vtx).hom

/-- The unit `m ↦ 1 ⊗ m` into `E(C̄^0(O))`. -/
noncomputable abbrev eta (m : roundCube.shiftedCubeComplex.X 0) :
    (ModuleCat.extendScalars toF2).obj (roundCube.shiftedCubeComplex.X 0) :=
  ((ModuleCat.extendRestrictScalarsAdj toF2).unit.app (roundCube.shiftedCubeComplex.X 0)).hom m

theorem proj_incl (a : DualNumber GroundRing) : proj (incl a) = a :=
  congrArg (fun f => ModuleCat.Hom.hom f a)
    (biproduct.ι_π_self (fun L : Vtx => roundCube.signedCube.obj L.1) vtx)

/-- `1 ⊗ (r + s X) = r(0) · (1 ⊗ 1) + s(0) · (1 ⊗ X)`. -/
theorem eta_incl (a : DualNumber GroundRing) :
    eta (incl a) = toF2 a.fst • eta (incl 1) + toF2 a.snd • eta (incl DualNumber.eps) := by
  have ha : a = a.fst • (1 : DualNumber GroundRing) + a.snd • DualNumber.eps := by
    ext <;> simp
  have key := congrArg (DFunLike.coe (((ModuleCat.extendRestrictScalarsAdj toF2).unit.app
    (roundCube.shiftedCubeComplex.X 0)).hom.comp incl)) ha
  rw [map_add, map_smul, map_smul] at key
  exact key

/-- `C̄^0_j(O)` is the image of `A_j`. -/
theorem grading_le (j : ℤ) {g : roundCube.shiftedCubeComplex.X 0}
    (hg : g ∈ roundCube.shiftedGrading 0 j) : ∃ a ∈ frobeniusGrading j, incl a = g := by
  have hj : j + 2 * (roundUnknot.numNeg : ℤ) - roundUnknot.numPos = j := by
    simp [roundUnknot_numNeg, roundUnknot_numPos]
  change g ∈ roundCube.chainGrading (0 + roundUnknot.numNeg)
    (j + 2 * roundUnknot.numNeg - roundUnknot.numPos) at hg
  rw [hj] at hg
  refine Submodule.iSup_induction _ (motive := fun g => ∃ a ∈ frobeniusGrading j, incl a = g) hg
    (fun L g hg' => ?_) ⟨0, zero_mem _, map_zero _⟩ ?_
  · have hL := Subsingleton.elim L vtx
    subst hL
    obtain ⟨a, ha, rfl⟩ := hg'
    exact ⟨a, ha, rfl⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩

theorem incl_mem {j : ℤ} {a : DualNumber GroundRing} (ha : a ∈ frobeniusGrading j) :
    incl a ∈ roundCube.shiftedGrading 0 j := by
  have hj : j + 2 * (roundUnknot.numNeg : ℤ) - roundUnknot.numPos = j := by
    simp [roundUnknot_numNeg, roundUnknot_numPos]
  show incl a ∈ roundCube.chainGrading (0 + roundUnknot.numNeg)
    (j + 2 * roundUnknot.numNeg - roundUnknot.numPos)
  rw [hj]
  exact Submodule.mem_iSup_of_mem (M := roundCube.signedCubeComplex.X (0 + roundUnknot.numNeg)) vtx
    ⟨a, ha, rfl⟩

theorem one_mem : (1 : DualNumber GroundRing) ∈ frobeniusGrading 1 :=
  show (1 : GroundRing) ∈ GroundRing.grading (1 - 1) ∧ (0 : GroundRing) ∈ GroundRing.grading (1 + 1)
    from ⟨by rw [sub_self]; exact SetLike.GradedOne.one_mem, zero_mem _⟩

theorem eps_mem : (DualNumber.eps : DualNumber GroundRing) ∈ frobeniusGrading (-1) :=
  show (0 : GroundRing) ∈ GroundRing.grading (-1 - 1) ∧
      (1 : GroundRing) ∈ GroundRing.grading (-1 + 1)
    from ⟨zero_mem _, by rw [neg_add_cancel]; exact SetLike.GradedOne.one_mem⟩

/-- Degree `1`: `ℤ·1 + ℤ·cX` goes to `F₂·(1 ⊗ 1)`. -/
theorem degPart_one : degPart roundCube 0 1 = Submodule.span (ZMod 2) {eta (incl 1)} := by
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.image_subset_iff.2 fun g hg => ?_)
    obtain ⟨a, ha, rfl⟩ := grading_le 1 hg
    have h : eta (incl a) ∈ Submodule.span (ZMod 2) {eta (incl 1)} := by
      rw [eta_incl a, toF2_eq_zero ha.2 (by norm_num), zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact h
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.subset_span ⟨incl 1, incl_mem one_mem, rfl⟩))

/-- Degree `-1`: `ℤ·X` goes to `F₂·(1 ⊗ X)`. -/
theorem degPart_neg_one :
    degPart roundCube 0 (-1) = Submodule.span (ZMod 2) {eta (incl DualNumber.eps)} := by
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.image_subset_iff.2 fun g hg => ?_)
    obtain ⟨a, ha, rfl⟩ := grading_le (-1) hg
    have h : eta (incl a) ∈ Submodule.span (ZMod 2) {eta (incl DualNumber.eps)} := by
      rw [eta_incl a, toF2_eq_zero ha.1 (by norm_num), zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact h
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.subset_span ⟨incl DualNumber.eps, incl_mem eps_mem, rfl⟩))

/-- Other degrees: `c^k·1`, `c^k·X` with `k ≥ 1` die at `c = 0`. -/
theorem degPart_eq_bot (j : ℤ) (h₁ : j ≠ 1) (h₂ : j ≠ -1) : degPart roundCube 0 j = ⊥ := by
  refine Submodule.span_eq_bot.2 fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨a, ha, rfl⟩ := grading_le j hg
  show eta (incl a) = 0
  rw [eta_incl a, toF2_eq_zero ha.1 (by omega), toF2_eq_zero ha.2 (by omega), zero_smul, zero_smul,
    add_zero]

/-- A functional `C̄^0(O) → F₂`, `m ↦ sel(proj m)` at `c = 0`, to see `1 ⊗ 1`, `1 ⊗ X` are nonzero. -/
noncomputable def psi (sel : DualNumber GroundRing →ₗ[GroundRing] GroundRing) :
    roundCube.shiftedCubeComplex.X 0 ⟶
      (ModuleCat.restrictScalars toF2).obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  ModuleCat.ofHom (X := roundCube.shiftedCubeComplex.X 0)
      (Y := (ModuleCat.restrictScalars toF2).obj (ModuleCat.of (ZMod 2) (ZMod 2)))
    { toFun := fun m => toF2 (sel (proj m))
      map_add' := fun m m' => by simp only [map_add]; try rfl
      map_smul' := fun r m => (congrArg (fun x => toF2 (sel x)) (LinearMap.map_smul proj r m)).trans
        (by rw [LinearMap.map_smul, smul_eq_mul, map_mul]; rfl) }

theorem psi_eq (sel : DualNumber GroundRing →ₗ[GroundRing] GroundRing)
    (m : roundCube.shiftedCubeComplex.X 0) :
    toF2 (sel (proj m)) = (((ModuleCat.extendRestrictScalarsAdj toF2).homEquiv _ _).symm
      (psi sel)).hom (eta m) := by
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply
    (((ModuleCat.extendRestrictScalarsAdj toF2).homEquiv _ _).symm (psi sel)) m
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem eta_incl_ne_zero (a : DualNumber GroundRing)
    (sel : DualNumber GroundRing →ₗ[GroundRing] GroundRing) (h : toF2 (sel a) ≠ 0) :
    eta (incl a) ≠ 0 := by
  intro h0
  apply h
  rw [← proj_incl a, psi_eq sel, h0, map_zero]

/-- The ranks of `Kh^{0,j}_{F₂}(O)`: `1` at `j = ±1`, `0` elsewhere. -/
theorem finrank_khF2_roundCube_zero (j : ℤ) :
    Module.finrank (ZMod 2) (roundCube.khF2 0 j) = if j = 1 ∨ j = -1 then 1 else 0 := by
  have : Subsingleton (roundCube.shiftedCubeComplex.X (0 + 1)) :=
    subsingleton_X roundCube (0 + 1) fun L => by
      rw [card_eq_zero_of_isEmpty, roundUnknot_numNeg]; omega
  have : Subsingleton (roundCube.shiftedCubeComplex.X (0 - 1)) :=
    subsingleton_X roundCube (0 - 1) fun L => by
      rw [card_eq_zero_of_isEmpty, roundUnknot_numNeg]; omega
  rw [finrank_khF2_eq_degPart]
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [degPart_one, finrank_span_singleton (eta_incl_ne_zero 1
        (TrivSqZeroExt.fstHom GroundRing GroundRing GroundRing).toLinearMap (by simp))]
    · rw [degPart_neg_one, finrank_span_singleton (eta_incl_ne_zero DualNumber.eps
        (TrivSqZeroExt.sndHom GroundRing GroundRing) (by simp))]
  · rw [not_or] at h
    rw [degPart_eq_bot j h.1 h.2, finrank_bot]

/-- `Kh^{i,j}_{F₂}` is finite-dimensional over `ZMod 2`, for every diagram and cube. -/
theorem khF2_finiteDimensional {D : PlaneDiagram} (Q : D.CubeOfResolutions) (i j : ℤ) :
    FiniteDimensional (ZMod 2) (Q.khF2 i j) := inferInstance

/-- The round unknot has `Kh^{0,1}_{F₂} = Kh^{0,-1}_{F₂} = F₂`. Fails for
`c ↦ 1`, for `c` kept and for the undgraded sum (rank `2` at `(0, 1)`). -/
theorem khF2_roundCube_zero_pm_one : Module.finrank (ZMod 2) (roundCube.khF2 0 1) = 1 ∧
    Module.finrank (ZMod 2) (roundCube.khF2 0 (-1)) = 1 := by
  rw [finrank_khF2_roundCube_zero, finrank_khF2_roundCube_zero]; simp

/-- Every other `Kh^{i,j}_{F₂}` of the round unknot vanishes. Fails for `c` kept (rank `2`
at `(0, 3)`). -/
theorem khF2_roundCube_eq_zero (i j : ℤ) (h : i ≠ 0 ∨ (j ≠ 1 ∧ j ≠ -1)) :
    Module.finrank (ZMod 2) (roundCube.khF2 i j) = 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [finrank_khF2_roundCube_zero, if_neg]
    rintro (rfl | rfl) <;> simp at h
  · have := subsingleton_X roundCube i fun L => by
      rw [card_eq_zero_of_isEmpty, roundUnknot_numNeg]; omega
    exact finrank_khF2_eq_zero roundCube i j

/-- On the round unknot the degree-`j` parts exhaust `F₂ ⊗ A`: the ranks in degree `0` sum to
`2`. Fails for reduced homology (total `1`). -/
theorem khF2_roundCube_sum :
    ∑ j ∈ Finset.Icc (-3 : ℤ) 3, Module.finrank (ZMod 2) (roundCube.khF2 0 j) = 2 := by
  simp only [finrank_khF2_roundCube_zero]
  decide

/-- `Kh^{i,j}_{F₂} = 0` when `i < -n₋` or `i > n₊` (from `|F(x)| = n₋ + i`, L–S p. 4). -/
theorem khF2_eq_zero_of_lt_or_gt {D : PlaneDiagram} (Q : D.CubeOfResolutions) (i j : ℤ)
    (h : i < -(D.numNeg : ℤ) ∨ (D.numPos : ℤ) < i) : Module.finrank (ZMod 2) (Q.khF2 i j) = 0 := by
  have := subsingleton_X Q i fun L hL => by
    have h1 := card_crossingFinset_le D
    have h2 : L.card ≤ D.crossingFinset.card := (Finset.card_le_univ L).trans_eq (Fintype.card_coe _)
    omega
  exact finrank_khF2_eq_zero Q i j

/-- A1 (agreement, not counted): at `c = 0` over `ZMod 2`, `c ↦ 0`, `Δ(X) = X ⊗ X`,
`Δ(1) = 1 ⊗ X + X ⊗ 1` and `m(X, X) = 0`: the labels pass as clause (3) of L–S p. 5 prints. -/
theorem frobenius_modTwo : MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ => (0 : ZMod 2))
      Khovanov.GroundRing.c = 0 ∧
    Khovanov.deformedComul (ZMod 2) 0 (DualNumber.eps : DualNumber (ZMod 2)) =
      (DualNumber.eps : DualNumber (ZMod 2)) ⊗ₜ[ZMod 2] (DualNumber.eps : DualNumber (ZMod 2)) ∧
    Khovanov.deformedComul (ZMod 2) 0 (1 : DualNumber (ZMod 2)) =
      (1 : DualNumber (ZMod 2)) ⊗ₜ[ZMod 2] (DualNumber.eps : DualNumber (ZMod 2)) +
        (DualNumber.eps : DualNumber (ZMod 2)) ⊗ₜ[ZMod 2] (1 : DualNumber (ZMod 2)) ∧
    (DualNumber.eps : DualNumber (ZMod 2)) * DualNumber.eps = 0 := by
  refine ⟨?_, ?_, ?_, DualNumber.eps_mul_eps⟩
  · simp [Khovanov.GroundRing.c]
  · simp [Khovanov.deformedComul, Khovanov.comul]
  · simp [Khovanov.deformedComul, Khovanov.comul]

end Khovanov.ModTwoSanity
