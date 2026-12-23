/-
Tests of the singular classes of peripheral classes.
-/
import Canon.ThreeDIndex.PeripheralClass
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.ThreeDIndex.Curves
import Canon.Lemmas.ThreeDIndex.BipyramidSurface
import Canon.Lemmas.ThreeDIndex.BoundingFlux
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Lemmas.ThreeDIndex.FigureEightImageClass
import Canon.Lemmas.ThreeDIndex.MoveWitness
import Canon.Lemmas.ThreeDIndex.Relabelling
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic.NormNum

/-!
# Tests of peripheral classes in singular homology

* `centreToSide_zero`, `centreToSide_one`: the segment runs from the centre of the truncation
  triangle to the midpoint of its side.
* `singularChainBoundary_peripheralChain`: the chain of a cycle is a singular cycle.
* `sidePath_mem_truncationSurface`: it lies on the truncation surface, which is not empty and
  does not contain the barycentre of a tetrahedron (`truncationSurface_figureEight`).
* `IsImageClass.refl`, `IsImageClass.symm`, `IsImageClass.add`, `IsImageClass.neg`: every class is
  its own image, for one manifold being one class is symmetric, and taking images is additive.
* `isImageClass_relabel`: for two numberings of one triangulation the class with the same fluxes
  through the same sides is the image.
* `isImageClass_carriedAlong`: a homeomorphism carries every class of a triangulation to the
  class with the same fluxes of the triangulation carried along it.
* `winding_peripheralChain_meridian`, `isImageClass_figureEight`: on the figure-eight
  triangulation a circle-valued function winds once around the meridian, so that the meridian
  class is its own image and the zero class is not.
* `truncationSurface_figureEightThreeHere`: the triangulation by three tetrahedra of the same
  space has the same truncation surface.
* `isImageClass_iff_eq`, `existsUnique_isImageClass_twoThree`: each class of the figure-eight cusp
  has exactly one image, itself, and exactly one across the 2–3 move.
* `not_isImageClass_boundingFlux`: a class that bounds in the manifold is not zero in the homology
  of its boundary.
-/

noncomputable section

open Finset Opposite
open scoped Simplicial

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
  {N : Type*} [TopologicalSpace N]

theorem centreToSide_zero (a b : Fin 4) (c : Fin 4) :
    centreToSide a b 0 c = if c = a then 2 / 3 else 1 / 9 := by
  simp only [centreToSide, Set.Icc.coe_zero]
  split_ifs <;> norm_num

theorem centreToSide_one (a b : Fin 4) (c : Fin 4) :
    centreToSide a b 1 c = if c = a then 2 / 3 else if c = b then 0 else 1 / 6 := by
  simp only [centreToSide, Set.Icc.coe_one]
  split_ifs <;> norm_num

/-- The segments lie on the truncation surface. -/
theorem sidePath_mem_truncationSurface (t : T.Tet) (a b : Fin 4) (hab : a ≠ b) (ha : T.ideal t a)
    (s : unitInterval) : T.sidePath (ContinuousMap.id M) t a b hab s ∈ T.truncationSurface :=
  ⟨t, a, ⟨centreToSide a b s, centreToSide_mem _ a b hab s⟩, ha, by simp [centreToSide], rfl⟩

/-- The singular simplex of a side. -/
private def sideSimplex (g : C(M, N)) (t : T.Tet) (a b : Fin 4) (hab : a ≠ b) :
    (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌ :=
  SingularSimplex.ofMap ((T.sidePath g t a b hab).comp ⟨stdSimplexHomeomorphUnitInterval,
    stdSimplexHomeomorphUnitInterval.continuous⟩)

private theorem peripheralChain_eq (g : C(M, N)) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    T.peripheralChain g φ = ∑ t, ∑ a, ∑ b,
      if hab : a = b then 0 else Finsupp.single (sideSimplex g t a b hab) (φ t a b) := rfl

theorem peripheralChain_add (g : C(M, N)) (φ ψ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    T.peripheralChain g (φ + ψ) = T.peripheralChain g φ + T.peripheralChain g ψ := by
  simp only [peripheralChain_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem peripheralChain_zero (g : C(M, N)) : T.peripheralChain g 0 = 0 := by
  simp [peripheralChain_eq]

theorem peripheralChain_neg (g : C(M, N)) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    T.peripheralChain g (-φ) = -T.peripheralChain g φ :=
  eq_neg_of_add_eq_zero_left (by rw [← peripheralChain_add, neg_add_cancel, peripheralChain_zero])

private theorem coe_refl {X : Type*} [TopologicalSpace X] :
    (Homeomorph.refl X : C(X, X)) = ContinuousMap.id X := rfl

/-- **Every class is its own image** under the identity. -/
theorem IsImageClass.refl (x : T.PeripheralHomology) :
    IsImageClass (Homeomorph.refl M) T x x := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨φ, φ, rfl, rfl, 0, zero_mem _, by simp⟩

variable {T' : GluedTetrahedra N} {f : M ≃ₜ N}

/-- Images add. -/
theorem IsImageClass.add {x y : T.PeripheralHomology} {x' y' : T'.PeripheralHomology}
    (h : IsImageClass f T' x x') (h' : IsImageClass f T' y y') :
    IsImageClass f T' (x + y) (x' + y') := by
  obtain ⟨φ, φ', rfl, rfl, z, hz, he⟩ := h
  obtain ⟨ψ, ψ', rfl, rfl, w, hw, he'⟩ := h'
  refine ⟨φ + ψ, φ' + ψ', rfl, rfl, z + w, add_mem hz hw, ?_⟩
  rw [AddSubgroup.coe_add, AddSubgroup.coe_add, peripheralChain_add, peripheralChain_add,
    map_add, ← he, ← he']
  abel

/-- The image of the opposite class is opposite. -/
theorem IsImageClass.neg {x : T.PeripheralHomology} {x' : T'.PeripheralHomology}
    (h : IsImageClass f T' x x') : IsImageClass f T' (-x) (-x') := by
  obtain ⟨φ, φ', rfl, rfl, z, hz, he⟩ := h
  refine ⟨-φ, -φ', rfl, rfl, -z, neg_mem hz, ?_⟩
  rw [AddSubgroup.coe_neg, AddSubgroup.coe_neg, peripheralChain_neg, peripheralChain_neg,
    map_neg, ← he]
  abel

/-- **One manifold.**  For triangulations of one space with one truncation surface, to be one
class under the identity is symmetric. -/
theorem IsImageClass.symm {T₁ : GluedTetrahedra M}
    (hs : T.truncationSurface = T₁.truncationSurface)
    {x : T.PeripheralHomology} {x₁ : T₁.PeripheralHomology}
    (h : IsImageClass (Homeomorph.refl M) T₁ x x₁) :
    IsImageClass (Homeomorph.refl M) T x₁ x := by
  obtain ⟨φ, φ', rfl, rfl, z, hz, he⟩ := h
  refine ⟨φ', φ, rfl, rfl, -z, hs ▸ neg_mem hz, ?_⟩
  rw [map_neg, ← he, neg_sub]
  rfl

/-! ### The chain of a cycle is a cycle -/

private def atPoint (t : T.Tet) (a b : Fin 4) (g : C(M, N)) (hab : a ≠ b) (s : unitInterval) :
    (TopCat.toSSet.obj (TopCat.of N)) _⦋0⦌ :=
  SingularSimplex.ofMap (ContinuousMap.const _ (T.sidePath g t a b hab s))

private theorem boundary_sideSimplex (g : C(M, N)) (t : T.Tet) (a b : Fin 4) (hab : a ≠ b)
    (n : ℤ) :
    AlgebraicTopology.singularChainBoundary N 1 (Finsupp.single (sideSimplex g t a b hab) n) =
      Finsupp.single (atPoint t a b g hab 1) n - Finsupp.single (atPoint t a b g hab 0) n := by
  refine (AlgebraicTopology.singularChainBoundary_single_succ 0 _ n).trans ?_
  rw [Fin.sum_univ_two]
  have e : ∀ i : Fin 2, (TopCat.toSSet.obj (TopCat.of N)).δ i (sideSimplex g t a b hab) =
      atPoint t a b g hab (if i = 0 then 1 else 0) := by
    intro i
    rw [sideSimplex, SingularSimplex.δ_ofMap, atPoint]
    congr 1
    refine ContinuousMap.ext fun z => ?_
    show T.sidePath g t a b hab _ = T.sidePath g t a b hab _
    congr 1
    have hz : z = ⟨Pi.single 0 1, single_mem_stdSimplex _ _⟩ := Subsingleton.elim _ _
    subst hz
    have h : (stdSimplex.map i.succAbove
        (⟨Pi.single 0 1, single_mem_stdSimplex _ _⟩ : stdSimplex ℝ (Fin 1))) =
        ⟨Pi.single (i.succAbove 0) 1, single_mem_stdSimplex _ _⟩ := stdSimplex.map_vertex _ _
    show stdSimplexHomeomorphUnitInterval (stdSimplex.map i.succAbove _) = _
    rw [h]
    fin_cases i
    · exact stdSimplexHomeomorphUnitInterval_one
    · exact stdSimplexHomeomorphUnitInterval_zero
  rw [e, e]
  simp [sub_eq_add_neg]

/-- The point at a centre or midpoint, with the junk value of the diagonal left out. -/
private def endChain (g : C(M, N)) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (s : unitInterval)
    (t : T.Tet) (a b : Fin 4) : AlgebraicTopology.singularChain N 0 :=
  if hab : a = b then 0 else Finsupp.single (atPoint t a b g hab s) (φ t a b)

/-- The midpoints of two glued sides are one point. -/
private theorem atPoint_glue (g : C(M, N)) (f : T.Face) (a : Fin 4)
    (ha : a ≠ (T.side (f, false)).2) (hb : T.perm f a ≠ (T.side (f, true)).2) :
    atPoint (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 g hb 1 =
      atPoint (T.side (f, false)).1 a (T.side (f, false)).2 g ha 1 := by
  refine congrArg (fun p => SingularSimplex.ofMap (ContinuousMap.const _ p)) ?_
  show g (T.homeo (Quot.mk _ _)) = g (T.homeo (Quot.mk _ _))
  congr 2
  symm
  refine Quot.sound ⟨f, rfl, ?_, rfl, funext fun c => ?_⟩
  · show centreToSide _ _ 1 _ = 0
    rw [centreToSide_one, if_neg ha.symm, if_pos rfl]
  · show centreToSide _ _ 1 c = centreToSide _ _ 1 ((T.perm f).symm c)
    rw [centreToSide_one, centreToSide_one]
    obtain ⟨d, rfl⟩ := (T.perm f).surjective c
    simp [Equiv.symm_apply_apply, ← T.perm_apex f, (T.perm f).injective.eq_iff]

/-- **The chain of a cycle is a singular cycle.** -/
theorem singularChainBoundary_peripheralChain (g : C(M, N)) (φ : T.peripheralCycles) :
    AlgebraicTopology.singularChainBoundary N 1 (T.peripheralChain g φ.1) = 0 := by
  obtain ⟨φ, hdiag, hsum, hglue, -⟩ := φ
  have key : AlgebraicTopology.singularChainBoundary N 1 (T.peripheralChain g φ) =
      ∑ t, ∑ a, ∑ b, endChain g φ 1 t a b - ∑ t, ∑ a, ∑ b, endChain g φ 0 t a b := by
    simp only [peripheralChain_eq, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    unfold endChain
    split_ifs with hab
    · simp
    · exact boundary_sideSimplex g t a b hab _
  rw [key, sub_eq_zero]
  have hzero : ∑ t, ∑ a, ∑ b, endChain g φ 0 t a b = 0 := by
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a _ => ?_
    have hne : ∀ a : Fin 4, a ≠ a + 1 := by decide
    have hp : ∀ b (hab : a ≠ b),
        atPoint t a b g hab 0 = atPoint t a (a + 1) g (hne a) 0 := fun b hab => by
      refine congrArg (fun p => SingularSimplex.ofMap (ContinuousMap.const _ p)) ?_
      show g (T.homeo (Quot.mk _ _)) = g (T.homeo (Quot.mk _ _))
      congr 4
      refine Subtype.ext (funext fun c => ?_)
      simp only [centreToSide_zero]
    rw [Finset.sum_congr rfl fun b _ => (show endChain g φ 0 t a b =
        Finsupp.single (atPoint t a (a + 1) g (hne a) 0) (φ t a b) by
      unfold endChain
      split_ifs with hab
      · subst hab; rw [hdiag, Finsupp.single_zero]
      · rw [hp b hab]), ← Finsupp.single_finsetSum, hsum, Finsupp.single_zero]
  rw [hzero]
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  rw [← Fintype.sum_prod_type' (f := fun t b => ∑ a, endChain g φ 1 t a b), ← T.side.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  unfold endChain
  by_cases ha : a = (T.side (f, false)).2
  · rw [dif_pos ha, dif_pos (by rw [ha, T.perm_apex]), add_zero]
  · have hb : T.perm f a ≠ (T.side (f, true)).2 := by
      rw [← T.perm_apex]; exact fun h => ha ((T.perm f).injective h)
    rw [dif_neg ha, dif_neg hb, atPoint_glue g f a ha hb, hglue f a ha, ← Finsupp.single_add,
      neg_add_cancel, Finsupp.single_zero]

/-! ### Two triangulations of one manifold -/

/-- **Two triangulations.**  When the tetrahedra and their vertices are renumbered, a class is
the image of the class with the same fluxes through the same sides. -/
theorem isImageClass_relabel (e : Equiv.Perm T.Tet) (σ : T.Tet → Equiv.Perm (Fin 4))
    (φ : T.peripheralCycles) :
    ∃ φ' : (T.relabel e σ).peripheralCycles,
      (∀ t a b, φ'.1 (e t) (σ t a) (σ t b) = φ.1 t a b) ∧
        IsImageClass (Homeomorph.refl M) (T.relabel e σ) (QuotientAddGroup.mk φ)
          (QuotientAddGroup.mk φ') := by
  obtain ⟨φ, hdiag, hsum, hglue, hideal⟩ := φ
  let ψ : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b =>
    φ (e.symm t) ((σ (e.symm t)).symm a) ((σ (e.symm t)).symm b)
  have hψ : ∀ t a b, ψ (e t) (σ t a) (σ t b) = φ t a b := fun t a b => by simp [ψ]
  refine ⟨⟨ψ, fun t a => hdiag _ _, fun t a =>
    (Equiv.sum_comp (σ (e.symm t)).symm (φ (e.symm t) _)).trans (hsum _ _), fun f a ha => ?_,
    fun t a b h => hideal _ _ _ h⟩, hψ, _, _, rfl, rfl, 0, zero_mem _, ?_⟩
  · obtain ⟨a, rfl⟩ := (σ (T.side (f, false)).1).surjective a
    show ψ (e (T.side (f, true)).1) (T.relabelPerm σ f _) (σ (T.side (f, true)).1 _) =
      -ψ (e (T.side (f, false)).1) (σ (T.side (f, false)).1 a) (σ (T.side (f, false)).1 _)
    rw [relabelPerm_apply, hψ, hψ]
    exact hglue f a fun h => ha (congrArg _ h)
  · rw [map_zero, sub_eq_zero, coe_refl]
    simp only [peripheralChain_eq]
    refine (Fintype.sum_equiv e _ _ fun t => Fintype.sum_equiv (σ t) _ _ fun a =>
      Fintype.sum_equiv (σ t) _ _ fun b => ?_).symm
    by_cases hab : a = b
    · rw [dif_pos hab, dif_pos (congrArg _ hab)]
    rw [dif_neg hab, dif_neg ((σ t).injective.ne hab), hψ]
    refine congrArg (fun s => Finsupp.single s (φ t a b)) <| congrArg SingularSimplex.ofMap <|
      ContinuousMap.ext fun z => ?_
    show T.homeo (Quot.mk _ _) = T.homeo ((T.relabelHomeo e σ).symm (Quot.mk _ _))
    refine congrArg T.homeo ((Homeomorph.eq_symm_apply _).2 ?_)
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun c => ?_))
    obtain ⟨d, rfl⟩ := (σ t).surjective c
    show centreToSide a b _ ((σ t).symm (σ t d)) = centreToSide (σ t a) (σ t b) _ (σ t d)
    simp [centreToSide, (σ t).injective.eq_iff]

variable (T) in
/-- The triangulation carried along a homeomorphism. -/
@[reducible] def carriedAlong (f : M ≃ₜ N) : GluedTetrahedra N where
  Tet := T.Tet
  Face := T.Face
  side := T.side
  perm := T.perm
  perm_apex := T.perm_apex
  ideal := T.ideal
  ideal_perm := T.ideal_perm
  homeo := T.homeo.trans f

/-- **Two manifolds.**  In the triangulation carried along a homeomorphism, the image of a class
is the class with the same fluxes. -/
theorem isImageClass_carriedAlong (f : M ≃ₜ N) (φ : T.peripheralCycles) :
    IsImageClass f (T.carriedAlong f) (QuotientAddGroup.mk φ)
      (QuotientAddGroup.mk (s := (T.carriedAlong f).peripheralBoundaries.addSubgroupOf _)
        ⟨φ.1, φ.2⟩) :=
  ⟨φ, ⟨φ.1, φ.2⟩, rfl, rfl, 0, zero_mem _, by rw [map_zero, sub_eq_zero]; rfl⟩

/-! ### The meridian of the figure-eight knot -/

section FigureEight

open IdealExamples IndexExamples

/-- Weights of the six edges of each tetrahedron whose differences across each face are constant. -/
private def edgeValue (t : Bool) (x : Fin 4 → ℝ) : ℝ :=
  if t then -x 0 * x 1 + x 2 * x 3 else x 0 * x 1 + x 0 * x 2 + x 2 * x 3

private def edgeTotal (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3

private theorem edgeTotal_pos {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron fun _ => True) : 0 < edgeTotal x := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hx
  rw [Fin.sum_univ_four] at h1
  have h := h0 0; have h' := h0 1; have h'' := h0 2; have h''' := h0 3
  have g := h2 0 trivial; have g' := h2 1 trivial; have g'' := h2 2 trivial
  have g''' := h2 3 trivial
  unfold edgeTotal
  nlinarith

private theorem continuous_edgeValue (t : Bool) : Continuous (edgeValue t) := by
  cases t <;> unfold edgeValue <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

private theorem continuous_edgeTotal : Continuous edgeTotal := by
  unfold edgeTotal; fun_prop

/-- The circle-valued function on the figure-eight complement with the tetrahedral values
`edgeValue / edgeTotal`. -/
private def theta : C(GluedSpace figureEightSide figureEightPerm fun _ _ => True,
    AddCircle (1 : ℝ)) where
  toFun := Quot.lift (fun p => ((edgeValue p.1 p.2.1 / edgeTotal p.2.1 : ℝ) : AddCircle (1 : ℝ)))
    (by
      rintro ⟨t, x, hx⟩ ⟨t', y, hy⟩ ⟨f, h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have hD := edgeTotal_pos hx
      have ht : t = false := h1.trans rfl
      have ht' : t' = true := h3.trans rfl
      subst ht ht'
      subst h4
      suffices h : ∃ n : ℤ, edgeValue true (x ∘ (figureEightPerm f).symm) /
          edgeTotal (x ∘ (figureEightPerm f).symm) =
            edgeValue false x / edgeTotal x + (n : ℝ) by
        obtain ⟨n, hn⟩ := h
        rw [hn, AddCircle.coe_add, eq_comm, add_eq_left]
        exact AddCircle.coe_eq_zero_iff (1 : ℝ) |>.2 ⟨n, by simp⟩
      have hzero : x f = 0 := h2
      suffices h : edgeTotal (x ∘ (figureEightPerm f).symm) = edgeTotal x ∧
          edgeValue true (x ∘ (figureEightPerm f).symm) =
            edgeValue false x + ((![0, -1, 0, -1] : Fin 4 → ℤ) f : ℝ) * edgeTotal x by
        exact ⟨_, by rw [h.1, h.2, add_div, mul_div_cancel_right₀ _ hD.ne']⟩
      clear h1 h2 h3 hy hD
      fin_cases f <;>
        simp [edgeValue, edgeTotal, figureEightPerm] at hzero ⊢ <;>
        simp only [hzero] <;> constructor <;> ring)
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun t => by
    refine (AddCircle.continuous_mk' _).comp (Continuous.div ?_ ?_ ?_)
    · exact (continuous_edgeValue t).comp continuous_subtype_val
    · exact continuous_edgeTotal.comp continuous_subtype_val
    · exact fun x => (edgeTotal_pos x.2).ne'

private instance (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  inferInstance

private instance (n : ℕ) : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ _).locallyPathConnectedSpace

private theorem exists_lift {n : ℕ} (c : C(stdSimplex ℝ (Fin (n + 1)), AddCircle (1 : ℝ))) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ z, ((L z : ℝ) : AddCircle (1 : ℝ)) = c z := by
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (c ⟨_, single_mem_stdSimplex ℝ 0⟩)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts c _ e he
  exact ⟨L, fun z => congrFun hL z⟩

/-- The change of a lift along a circle-valued segment. -/
private def segmentWinding (c : C(stdSimplex ℝ (Fin 2), AddCircle (1 : ℝ))) : ℝ :=
  (exists_lift c).choose ⟨_, single_mem_stdSimplex ℝ 1⟩ -
    (exists_lift c).choose ⟨_, single_mem_stdSimplex ℝ 0⟩

private theorem segmentWinding_eq (c : C(stdSimplex ℝ (Fin 2), AddCircle (1 : ℝ)))
    (L : C(stdSimplex ℝ (Fin 2), ℝ)) (hL : ∀ z, ((L z : ℝ) : AddCircle (1 : ℝ)) = c z) :
    segmentWinding c =
      L ⟨_, single_mem_stdSimplex ℝ 1⟩ - L ⟨_, single_mem_stdSimplex ℝ 0⟩ := by
  obtain ⟨L', hL'⟩ : ∃ L', L' = (exists_lift c).choose := ⟨_, rfl⟩
  have h' : ∀ z, ((L' z : ℝ) : AddCircle (1 : ℝ)) = c z := hL' ▸ (exists_lift c).choose_spec
  unfold segmentWinding
  rw [← hL']
  obtain ⟨n, hn⟩ : ∃ n : ℤ, L' ⟨_, single_mem_stdSimplex ℝ 0⟩ =
      L ⟨_, single_mem_stdSimplex ℝ 0⟩ + n := by
    have e := sub_eq_zero.2 ((h' ⟨_, single_mem_stdSimplex ℝ 0⟩).trans
      (hL ⟨_, single_mem_stdSimplex ℝ 0⟩).symm)
    rw [← AddCircle.coe_sub] at e
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e
    simp only [zsmul_eq_mul, mul_one] at hn
    exact ⟨n, by linarith⟩
  have key : (L' : stdSimplex ℝ (Fin 2) → ℝ) = fun z => L z + n :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq L'.continuous (by fun_prop)
      (funext fun z => by
        simp only [Function.comp_apply, AddCircle.coe_add, h', hL]
        rw [eq_comm, add_eq_left]
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩) _ hn
  rw [congrFun key, congrFun key]
  ring

/-- The winding of the function `theta` along a singular 1-chain. -/
private def winding :
    AlgebraicTopology.singularChain (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 1
      →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun σ => segmentWinding (theta.comp (SingularSimplex.toMap σ))

private theorem winding_singularChainBoundary
    (z : AlgebraicTopology.singularChain
      (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 2) :
    winding (AlgebraicTopology.singularChainBoundary _ 2 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | single τ n =>
    rw [show AlgebraicTopology.singularChainBoundary _ 2 (Finsupp.single τ n) = _ from
      AlgebraicTopology.singularChainBoundary_single_succ 1 τ n, Fin.sum_univ_three]
    obtain ⟨g, rfl⟩ : ∃ g, SingularSimplex.ofMap g = τ := ⟨_, SingularSimplex.ofMap_toMap τ⟩
    obtain ⟨L, hL⟩ := exists_lift (theta.comp g)
    have hw : ∀ i : Fin 3, winding (Finsupp.single
        ((TopCat.toSSet.obj (TopCat.of _)).δ i (SingularSimplex.ofMap g)) n) =
        n • (L ⟨_, single_mem_stdSimplex ℝ (i.succAbove 1)⟩ -
          L ⟨_, single_mem_stdSimplex ℝ (i.succAbove 0)⟩) := by
      intro i
      rw [SingularSimplex.δ_ofMap]
      simp only [winding, Finsupp.linearCombination_single, SingularSimplex.toMap_ofMap]
      rw [segmentWinding_eq _ (L.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)
        fun z => hL _]
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
    simp only [map_add, map_smul, hw]
    simp only [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
      show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl]
    simp
    ring

/-- The value of the winding at a cycle of fluxes. -/
private theorem winding_peripheralChain (φ : Bool → Fin 4 → Fin 4 → ℤ) :
    winding (figureEight.peripheralChain (ContinuousMap.id _) φ) =
      ∑ t : Bool, ∑ a : Fin 4, ∑ b : Fin 4, if a = b then 0 else (φ t a b : ℝ) *
        (edgeValue t (centreToSide a b 1) / edgeTotal (centreToSide a b 1) -
          edgeValue t (centreToSide a b 0) / edgeTotal (centreToSide a b 0)) := by
  simp only [peripheralChain_eq, map_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · simp
  · simp only [winding, Finsupp.linearCombination_single, sideSimplex,
      SingularSimplex.toMap_ofMap, zsmul_eq_mul]
    rw [segmentWinding_eq _ ⟨fun z => edgeValue t (centreToSide a b
        (stdSimplexHomeomorphUnitInterval z)) /
          edgeTotal (centreToSide a b (stdSimplexHomeomorphUnitInterval z)), ?_⟩ fun z => rfl]
    · show (φ t a b : ℝ) * (edgeValue t (centreToSide a b (stdSimplexHomeomorphUnitInterval _)) / _ -
        edgeValue t (centreToSide a b (stdSimplexHomeomorphUnitInterval _)) / _) = _
      rw [stdSimplexHomeomorphUnitInterval_zero, stdSimplexHomeomorphUnitInterval_one]
    · have hc : Continuous fun z : stdSimplex ℝ (Fin 2) =>
          centreToSide a b (stdSimplexHomeomorphUnitInterval z) :=
        continuous_pi fun c => by
          have := stdSimplexHomeomorphUnitInterval.continuous
          unfold centreToSide
          split_ifs <;> fun_prop
      refine Continuous.div ?_ ?_ fun z => (edgeTotal_pos (centreToSide_mem _ a b hab _)).ne'
      · exact (continuous_edgeValue t).comp hc
      · exact continuous_edgeTotal.comp hc

/-- The truncation surface of the figure-eight triangulation meets every truncation triangle and
misses the barycentres of the tetrahedra. -/
theorem truncationSurface_figureEight :
    figureEight.truncationSurface.Nonempty ∧
      figureEight.homeo (Quot.mk _ ⟨false, ⟨fun _ => 1 / 4,
        ⟨⟨fun _ => by norm_num, by simp⟩, fun _ _ => by norm_num⟩⟩⟩)
          ∉ figureEight.truncationSurface := by
  refine ⟨⟨_, sidePath_mem_truncationSurface (T := figureEight) false 0 1 (by decide) trivial 0⟩,
    ?_⟩
  rintro ⟨t, a, y, -, hy, he⟩
  have hinv : ∀ p q, GlueStep figureEightSide figureEightPerm (fun _ _ => True) p q →
      ((∀ c, (p.2 : Fin 4 → ℝ) c ≠ 2 / 3) ↔ ∀ c, (q.2 : Fin 4 → ℝ) c ≠ 2 / 3) := by
    rintro p q ⟨f, -, -, -, h⟩
    rw [h]
    exact ⟨fun h c => h _, fun h c => by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h (figureEightPerm f c)⟩
  have e := congrArg (Quot.lift (fun p : Σ _ : Bool,
      truncatedTetrahedron fun _ => True => ∀ c, (p.2 : Fin 4 → ℝ) c ≠ 2 / 3)
    fun p q h => propext (hinv p q h)) (figureEight.homeo.injective he)
  exact (e.mpr fun c => by norm_num) a hy

/-- The winding is one around the meridian. -/
theorem winding_peripheralChain_meridian :
    winding (figureEight.peripheralChain (ContinuousMap.id _)
      (figureEight.sideFlux meridianWeight)) = 1 := by
  have hv : ∀ t a b, figureEight.sideFlux meridianWeight t a b =
      if (t, a, b) = (false, 0, 2) then -1 else if (t, a, b) = (false, 0, 3) then 1
      else if (t, a, b) = (true, 2, 1) then 1 else if (t, a, b) = (true, 2, 3) then -1 else 0 := by
    decide +kernel
  rw [winding_peripheralChain]
  simp only [hv, centreToSide_one, centreToSide_zero, edgeValue, edgeTotal, Fin.sum_univ_four,
    Fintype.sum_bool]
  simp
  norm_num

/-- The winding is zero on boundaries. -/
private theorem winding_peripheralBoundary {φ : Bool → Fin 4 → Fin 4 → ℤ}
    (h : φ ∈ figureEight.peripheralBoundaries) :
    winding (figureEight.peripheralChain (ContinuousMap.id _) φ) = 0 := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w : Fin 4 → ℤ, u = fun v => w (figureEightVertexEquiv v) :=
    ⟨u ∘ figureEightVertexEquiv.symm, by simp⟩
  rw [winding_peripheralChain]
  simp only [sideFlux_vertexWeight, centreToSide_one, centreToSide_zero, edgeValue, edgeTotal,
    Fin.sum_univ_four, Fintype.sum_bool]
  simp
  simp only [
    show sideStart true 0 1 = 3 from rfl, show sideEnd true 0 1 = 0 from rfl,
    show sideStart true 0 2 = 0 from rfl, show sideEnd true 0 2 = 3 from rfl,
    show sideStart true 0 3 = 3 from rfl, show sideEnd true 0 3 = 3 from rfl,
    show sideStart true 1 0 = 1 from rfl, show sideEnd true 1 0 = 2 from rfl,
    show sideStart true 1 2 = 1 from rfl, show sideEnd true 1 2 = 1 from rfl,
    show sideStart true 1 3 = 2 from rfl, show sideEnd true 1 3 = 1 from rfl,
    show sideStart true 2 0 = 0 from rfl, show sideEnd true 2 0 = 0 from rfl,
    show sideStart true 2 1 = 0 from rfl, show sideEnd true 2 1 = 1 from rfl,
    show sideStart true 2 3 = 1 from rfl, show sideEnd true 2 3 = 0 from rfl,
    show sideStart true 3 0 = 2 from rfl, show sideEnd true 3 0 = 3 from rfl,
    show sideStart true 3 1 = 2 from rfl, show sideEnd true 3 1 = 2 from rfl,
    show sideStart true 3 2 = 3 from rfl, show sideEnd true 3 2 = 2 from rfl,
    show sideStart false 0 1 = 1 from rfl, show sideEnd false 0 1 = 1 from rfl,
    show sideStart false 0 2 = 1 from rfl, show sideEnd false 0 2 = 0 from rfl,
    show sideStart false 0 3 = 0 from rfl, show sideEnd false 0 3 = 1 from rfl,
    show sideStart false 1 0 = 2 from rfl, show sideEnd false 1 0 = 1 from rfl,
    show sideStart false 1 2 = 2 from rfl, show sideEnd false 1 2 = 2 from rfl,
    show sideStart false 1 3 = 1 from rfl, show sideEnd false 1 3 = 2 from rfl,
    show sideStart false 2 0 = 3 from rfl, show sideEnd false 2 0 = 2 from rfl,
    show sideStart false 2 1 = 2 from rfl, show sideEnd false 2 1 = 3 from rfl,
    show sideStart false 2 3 = 3 from rfl, show sideEnd false 2 3 = 3 from rfl,
    show sideStart false 3 0 = 0 from rfl, show sideEnd false 3 0 = 0 from rfl,
    show sideStart false 3 1 = 3 from rfl, show sideEnd false 3 1 = 0 from rfl,
    show sideStart false 3 2 = 0 from rfl, show sideEnd false 3 2 = 3 from rfl]
  ring

/-- **The figure-eight knot.** The meridian class is its own image and the zero class is not its
image. -/
theorem isImageClass_figureEight :
    let x : figureEight.PeripheralHomology :=
      QuotientAddGroup.mk ⟨_, IndexExamples.meridianFlux_mem.1⟩
    IsImageClass (Homeomorph.refl _) figureEight x x ∧
      ¬ IsImageClass (Homeomorph.refl _) figureEight x 0 := by
  intro x
  refine ⟨IsImageClass.refl x, ?_⟩
  rintro ⟨φ, φ', hφ, hφ', z, -, he⟩
  rw [coe_refl] at he
  have h := congrArg winding he
  rw [map_sub, winding_singularChainBoundary, sub_eq_zero] at h
  have h' := winding_peripheralBoundary
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff φ').1 hφ'))
  obtain ⟨ψ, hψ, hd⟩ : ∃ ψ ∈ figureEight.peripheralBoundaries,
      φ.1 = figureEight.sideFlux meridianWeight + ψ :=
    ⟨_, AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hφ.symm), by
      simp⟩
  rw [h', hd, peripheralChain_add, map_add, winding_peripheralBoundary hψ,
    winding_peripheralChain_meridian] at h
  norm_num at h

/-! ### The boundary torus and a change of triangulation -/

/-- The three tetrahedra after the 2–3 move have the truncation surface of the two. -/
theorem truncationSurface_figureEightThreeHere :
    MoveWitness.figureEightThreeHere.truncationSurface = figureEight.truncationSurface := by
  open IndexExamples.Bipyramid in
  ext y
  constructor
  · rintro ⟨k, a, x, -, hx, rfl⟩
    change figureEightHomeo.symm (Quot.mk _ ⟨k, x⟩) ∈ figureEight.truncationSurface
    obtain ⟨i, hi⟩ : ∃ i, newWeights k x.1 i = 2 / 3 :=
      ⟨![![0, 2, 3, 4], ![1, 0, 3, 4], ![0, 1, 2, 4]] k a, by
        fin_cases k <;> fin_cases a <;> simpa [newWeights] using hx⟩
    have hu := unbend_two_thirds (isNewPoint_newWeights k x) hi
    rw [← landNew_newWeights k x,
      show ∀ v, figureEightHomeo.symm (landNew v) = _ from backMap_landNew]
    rcases (isOldPoint_unbend (isNewPoint_newWeights k x)).2.2 with h | h
    · rw [landOld_true _ h]
      refine (FigureEightTorus.toSpace_mem_iff _).2 ?_
      obtain ⟨b, hb⟩ : ∃ b : Fin 4, ![4, 1, 3, 2] b = i := by
        fin_cases i <;> first | decide | exact absurd (h.symm.trans hu) (by norm_num)
      exact ⟨b, by simpa [piece, hb] using hu⟩
    · rw [landOld_false _ h]
      refine (FigureEightTorus.toSpace_mem_iff _).2 ?_
      obtain ⟨b, hb⟩ : ∃ b : Fin 4, ![0, 1, 2, 3] b = i := by
        fin_cases i <;> first | decide | exact absurd (h.symm.trans hu) (by norm_num)
      exact ⟨b, by simpa [piece, hb] using hu⟩
  · rintro ⟨t, a, x, -, hx, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, oldWeights t x.1 i = 2 / 3 :=
      ⟨(if t then ![4, 1, 3, 2] else ![0, 1, 2, 3]) a, by
        cases t <;> fin_cases a <;> simpa [oldWeights] using hx⟩
    have hu := bend_two_thirds (isOldPoint_oldWeights t x) hi
    have hv := isNewPoint_bend (isOldPoint_oldWeights t x)
    show (Quot.mk _ ⟨t, x⟩ : TwoSpace) ∈ MoveWitness.figureEightThreeHere.truncationSurface
    have key : ∀ (k : Fin 3) (z : Piece) (b : Fin 4), z.1 b = 2 / 3 →
        landNew ⟨_, hv⟩ = Quot.mk _ ⟨k, z⟩ →
        (Quot.mk _ ⟨t, x⟩ : TwoSpace) ∈ MoveWitness.figureEightThreeHere.truncationSurface := by
      intro k z b hb hz
      refine ⟨k, b, z, trivial, hb, ?_⟩
      show figureEightHomeo.symm _ = _
      rw [← hz, ← forthMap_landOld ⟨_, isOldPoint_oldWeights t x⟩, landOld_oldWeights]
      exact figureEightHomeo.symm_apply_apply (Quot.mk _ ⟨t, x⟩)
    rcases hv.2.2 with h | h | h
    · obtain ⟨b, hb⟩ : ∃ b : Fin 4, ![0, 2, 3, 4] b = i := by
        fin_cases i <;> first | decide | exact absurd (h.symm.trans hu) (by norm_num)
      exact key 0 _ b (by simpa [piece, hb] using hu) (landNew_zero _ h)
    · obtain ⟨b, hb⟩ : ∃ b : Fin 4, ![1, 0, 3, 4] b = i := by
        fin_cases i <;> first | decide | exact absurd (h.symm.trans hu) (by norm_num)
      exact key 1 _ b (by simpa [piece, hb] using hu) (landNew_one _ h)
    · obtain ⟨b, hb⟩ : ∃ b : Fin 4, ![0, 1, 2, 4] b = i := by
        fin_cases i <;> first | decide | exact absurd (h.symm.trans hu) (by norm_num)
      exact key 2 _ b (by simpa [piece, hb] using hu) (landNew_two _ h)

/-- Each class of the figure-eight cusp has exactly one image under the identity, itself. -/
theorem isImageClass_iff_eq (x x' : figureEight.PeripheralHomology) :
    figureEight.IsImageClass (Homeomorph.refl _) figureEight x x' ↔ x = x' :=
  IndexExamples.isImageClass_figureEight_iff x x'

/-- **A change of triangulation.** Across the 2–3 move each class of the two tetrahedra is one
class of the three, and conversely. -/
theorem existsUnique_isImageClass_twoThree :
    (∀ x : figureEight.PeripheralHomology,
      ∃! x', figureEight.IsImageClass (Homeomorph.refl _)
        MoveWitness.figureEightThreeHere x x') ∧
    ∀ y : MoveWitness.figureEightThreeHere.PeripheralHomology,
      ∃! y', MoveWitness.figureEightThreeHere.IsImageClass (Homeomorph.refl _) figureEight
        y y' := by
  have : T2Space (GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
    GluedSpace.t2Space_of_forall_ideal fun _ _ => trivial
  obtain ⟨e, he, hd, hu⟩ := IndexExamples.exists_torus_truncationSurface_figureEight
  exact ⟨SpineCalculus.existsUnique_isImageClass_refl MoveWitness.isTorusCusped_figureEight.1
      MoveWitness.isTorusCusped_three rfl truncationSurface_figureEightThreeHere he hd hu,
    fun y => IndexExamples.existsUnique_isImageClass_figureEight MoveWitness.isTorusCusped_three.1
      truncationSurface_figureEightThreeHere y⟩

/-- **Homology of the boundary.** A class whose chain bounds in the manifold is not the image of
zero, nor zero the image of it. -/
theorem not_isImageClass_boundingFlux :
    ∃ φ : figureEight.peripheralCycles,
      (∃ z, AlgebraicTopology.singularChainBoundary _ 2 z =
        figureEight.peripheralChain (ContinuousMap.id _) φ.1) ∧
      ¬ figureEight.IsImageClass (Homeomorph.refl _) figureEight (QuotientAddGroup.mk φ) 0 ∧
      ¬ figureEight.IsImageClass (Homeomorph.refl _) figureEight 0 (QuotientAddGroup.mk φ) := by
  have hne : (QuotientAddGroup.mk ⟨_, boundingFlux_mem⟩ : figureEight.PeripheralHomology) ≠ 0 :=
    fun h => boundingFlux_notMem (AddSubgroup.mem_addSubgroupOf.1
      ((QuotientAddGroup.eq_zero_iff _).1 h))
  refine ⟨⟨_, boundingFlux_mem⟩, ?_,
    fun h => hne ((isImageClass_iff_eq _ _).1 h), fun h => hne ((isImageClass_iff_eq _ _).1 h).symm⟩
  obtain ⟨z, hz⟩ := exists_boundary_boundingFlux
  refine ⟨z, hz.trans (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)⟩
  show boundingFlux t a b • _ = _
  split_ifs with hab
  · subst hab
    rw [show boundingFlux t a a = 0 from boundingFlux_mem.1 t a, zero_smul]
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine congrArg (fun σ => Finsupp.single σ _) (congrArg SingularSimplex.ofMap
    (ContinuousMap.ext fun z => congrArg (fun x => figureEight.homeo (Quot.mk _ ⟨t, x⟩))
      (Subtype.ext (funext fun c => Eq.trans ?_ (FluxBounding.affine_spoke_apply a b hab z c)))))
  exact congrArg (fun p : Fin 2 → Fin 4 → ℝ => SingularSimplex.affine (n := 1) p z c)
    (funext fun i => by fin_cases i <;> rfl)

end FigureEight

end TuraevViro.GluedTetrahedra

end
