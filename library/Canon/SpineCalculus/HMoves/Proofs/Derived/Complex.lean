/-
Glued tetrahedra as a simplicial complex, by two barycentric subdivisions.
-/
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RealisationSpace

/-!
# The second derived complex of glued tetrahedra

Two barycentric subdivisions of glued tetrahedra without ideal vertices form a simplicial complex
on weights, with a map onto the triangulated space that is linear into one of the old tetrahedra
on each simplex.

These are auxiliary results for the connectivity of H-triangulations by moves.

## Main definitions

* `SpineCalculus.derivedPoint`: the point of a flag of flags with given weights.
* `SpineCalculus.flagLinear`: the linear map of weights on a flag of flags.

## Main results

* `SpineCalculus.exists_derivedMap`
* `SpineCalculus.apply_derivedMap_of_mem_facet`
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic TetrahedralGluing Canon.BarycentricChamber

namespace SpineCalculus

/-- The flags of flags of a gluing: the tetrahedra of its second barycentric subdivision. -/
abbrev FlagTwo (σ : Type) : Type := (σ × Equiv.Perm (Fin 4)) × Equiv.Perm (Fin 4)

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The second derived gluing of glued tetrahedra. -/
abbrev derivedGluing : TetrahedralGluing (FlagTwo T.Tet) :=
  secondSubdivision (pairedGluing T)

variable {T} (hI : ∀ t a, ¬ T.ideal t a)

/-- The point of a flag of flags with the weights `y` at its vertices. -/
def derivedPoint (p : Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)) : M :=
  point T hI p.1.1.1 (flagPoint (flagPoint p)).2

/-- The derived point respects the identifications of the second subdivision. -/
theorem derivedPoint_eq_of_glued {p q : Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)}
    (h : (derivedGluing T).Glued p q) : derivedPoint hI p = derivedPoint hI q :=
  congrArg (fun z => pairedMap hI ((pairedGluing T).flagMap
    ((subdivision (pairedGluing T)).flagMap z))) (Quot.sound h)

/-- The derived point depends continuously on the weights. -/
theorem continuous_derivedPoint (x : FlagTwo T.Tet) :
    Continuous fun y => derivedPoint hI ⟨x, y⟩ := by
  refine (continuous_point T hI x.1.1).comp (Continuous.subtype_mk
    (f := fun y : stdSimplex ℝ (Fin 4) => fun v => ofCentred
      (fun w => ofCentred (y : Fin 4 → ℝ) (x.2.symm w)) (x.1.2.symm v))
    (continuous_pi fun v => ?_) _)
  have hc : Continuous fun y : Fin 4 → ℝ => ofCentred y := by
    unfold ofCentred
    fun_prop
  exact (continuous_apply _).comp (hc.comp (continuous_pi fun w =>
    (continuous_apply _).comp (hc.comp continuous_subtype_val)))

/-- The map of the second derived glued space onto the triangulated space is a bijection. -/
theorem bijective_derivedPoint :
    Function.Bijective (Quot.lift (derivedPoint hI) fun _ _ h => derivedPoint_eq_of_glued hI h :
      (derivedGluing T).space → M) := by
  have hflag : ∀ {σ : Type} (G : TetrahedralGluing σ), Function.Bijective G.flagMap :=
    fun G => Function.bijective_iff_has_inverse.2
      ⟨G.orderMap, G.orderMap_flagMap, G.flagMap_orderMap⟩
  have h := (pairedMap_bijective hI).comp
    ((hflag (pairedGluing T)).comp (hflag (subdivision (pairedGluing T))))
  convert h using 1
  funext z
  obtain ⟨p⟩ := z
  rfl

variable [DecidableEq (derivedGluing T).Vertices] [Fintype (derivedGluing T).Vertices]

variable (T) in
/-- The second derived complex, on the weights at its vertices. -/
abbrev derivedComplex : Geometry.SimplicialComplex ℝ ((derivedGluing T).Vertices → ℝ) :=
  SpineModels.realise (derivedGluing T).simplicialComplex.toPreAbstractSimplicialComplex

/-- The second derived complex maps onto the triangulated Hausdorff space, bijectively and
continuously, the weights of a flag of flags going to its derived point. -/
theorem exists_derivedMap [T2Space M] [Nonempty M] :
    ∃ f : ((derivedGluing T).Vertices → ℝ) → M,
      ContinuousOn f (derivedComplex T).space ∧ BijOn f (derivedComplex T).space univ ∧
        ∀ p, f ((subdivision (pairedGluing T)).vertexWeights p) = derivedPoint hI p := by
  classical
  let W := (subdivision (pairedGluing T)).vertexWeights
  have hL : ∀ g, (subdivision (pairedGluing T)).vertexMap g = 1 := fun _ => rfl
  have hrange : Set.range W = (derivedComplex T).space := range_vertexWeights _ hL
  let F : (derivedGluing T).space → M :=
    Quot.lift (derivedPoint hI) fun _ _ h => derivedPoint_eq_of_glued hI h
  have hF : Continuous F := continuous_quot_lift _ (continuous_sigma (continuous_derivedPoint hI))
  have hFb : Function.Bijective F := bijective_derivedPoint hI
  let Φ : (derivedGluing T).space → (derivedComplex T).space :=
    Quot.lift (fun p => ⟨W p, hrange ▸ mem_range_self p⟩)
      fun _ _ h => Subtype.ext (vertexWeights_eq_of_glued _ h)
  have hΦb : Function.Bijective Φ := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      exact eq_of_vertexWeights_eq _ hL (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      obtain ⟨p, hp⟩ := hrange.symm.subset hz
      exact ⟨Quot.mk _ p, Subtype.ext hp⟩
  have hΦc : Continuous Φ := by
    refine continuous_quot_lift _ (continuous_sigma fun x => ?_)
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : (derivedGluing T).cornerVertex (x, i) = v
    · simp only [if_pos h]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [if_neg h]
      exact continuous_const
  let e : (derivedGluing T).space ≃ₜ (derivedComplex T).space :=
    hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb)
  refine ⟨fun z => if hz : z ∈ (derivedComplex T).space then F (e.symm ⟨z, hz⟩)
    else Classical.arbitrary M, ?_, ⟨mapsTo_univ _ _, ?_, ?_⟩, fun p => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ((hF.comp e.symm.continuous).congr fun z => ?_)
    simp [Set.domRestrict]
  · intro z hz z' hz' h
    simp only [dif_pos hz, dif_pos hz'] at h
    exact congrArg Subtype.val (e.symm.injective (hFb.1 h))
  · intro m _
    obtain ⟨q, rfl⟩ := hFb.2 m
    exact ⟨e q, (e q).2, by simp only [dif_pos (e q).2, Subtype.coe_eta, e.symm_apply_apply]⟩
  · have hp : W p ∈ (derivedComplex T).space := hrange ▸ mem_range_self p
    change dite (W p ∈ (derivedComplex T).space) _ _ = _
    rw [dif_pos hp, show (⟨W p, hp⟩ : (derivedComplex T).space) = e (Quot.mk _ p) from rfl,
      e.symm_apply_apply]

variable (T) in
/-- The coordinates in its old tetrahedron of a point of a flag of flags, as a linear function of
the weights at the vertices. -/
def flagLinear (x : FlagTwo T.Tet) :
    ((derivedGluing T).Vertices → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun z := fun v => ofCentred
    (fun w => ofCentred (fun i => z ((derivedGluing T).cornerVertex (x, i))) (x.2.symm w))
    (x.1.2.symm v)
  map_add' z z' := by
    funext v
    have key : ∀ y y' : Fin 4 → ℝ, ofCentred (y + y') = ofCentred y + ofCentred y' := fun y y' => by
      funext j
      fin_cases j <;> simp [ofCentred] <;> ring
    show ofCentred (fun w => ofCentred
      ((fun i => z ((derivedGluing T).cornerVertex (x, i))) +
        fun i => z' ((derivedGluing T).cornerVertex (x, i))) (x.2.symm w)) (x.1.2.symm v) = _
    rw [key]
    exact congrFun (key _ _) _
  map_smul' c z := by
    funext v
    have key : ∀ y : Fin 4 → ℝ, ofCentred (c • y) = c • ofCentred y := fun y => by
      funext j
      fin_cases j <;> simp [ofCentred] <;> ring
    show ofCentred (fun w => ofCentred
      (c • fun i => z ((derivedGluing T).cornerVertex (x, i))) (x.2.symm w)) (x.1.2.symm v) = _
    rw [key]
    exact congrFun (key _) _

omit [Fintype (derivedGluing T).Vertices] in
/-- On the simplex of a flag of flags a map with the derived points for values is the linear map
into the old tetrahedron followed by the map of that tetrahedron. -/
theorem apply_derivedMap_of_mem_facet {f : ((derivedGluing T).Vertices → ℝ) → M}
    (hf : ∀ p, f ((subdivision (pairedGluing T)).vertexWeights p) = derivedPoint hI p)
    (x : FlagTwo T.Tet) {z : (derivedGluing T).Vertices → ℝ}
    (hz : z ∈ convexHull ℝ (SpineModels.corner '' ((derivedGluing T).facet x : Set _))) :
    ∃ h : flagLinear T x z ∈ stdSimplex ℝ (Fin 4),
      f z = point T hI x.1.1 ⟨flagLinear T x z, h⟩ := by
  classical
  have hL : ∀ g, (subdivision (pairedGluing T)).vertexMap g = 1 := fun _ => rfl
  let y : Fin 4 → ((derivedGluing T).Vertices → ℝ) :=
    fun i => SpineModels.corner ((derivedGluing T).cornerVertex (x, i))
  have himg : SpineModels.corner '' ((derivedGluing T).facet x : Set _) = Set.range y := by
    ext w
    simp [facet, y]
  let A : (Fin 4 → ℝ) →ₗ[ℝ] ((derivedGluing T).Vertices → ℝ) :=
    ∑ i, (LinearMap.proj i).smulRight (y i)
  have hA : convexHull ℝ (Set.range y) = A '' stdSimplex ℝ (Fin 4) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, A.image_convexHull, ← Set.range_comp]
    congr 2
    funext i
    simp [A, Pi.single_apply]
  rw [himg, hA] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hweights : A w = (subdivision (pairedGluing T)).vertexWeights ⟨x, w, hw⟩ := by
    funext v
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexWeights]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (derivedGluing T).cornerVertex (x, i) = v
    · rw [if_pos h, show y i v = 1 from h ▸ Pi.single_eq_same _ 1, mul_one]
      rfl
    · rw [if_neg h, show y i v = 0 from Pi.single_eq_of_ne' h 1, mul_zero]
  have hlin : flagLinear T x (A w) =
      ((flagPoint (flagPoint (⟨x, w, hw⟩ : Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)))).2 :
        Fin 4 → ℝ) := by
    funext v
    have hy : (fun i => A w ((derivedGluing T).cornerVertex (x, i))) = w := funext fun i => by
      rw [hweights]
      exact (subdivision (pairedGluing T)).vertexWeights_apply hL ⟨x, w, hw⟩ i
    show ofCentred (fun u => ofCentred (fun i => A w ((derivedGluing T).cornerVertex (x, i)))
      (x.2.symm u)) (x.1.2.symm v) = _
    rw [hy]
    rfl
  refine ⟨hlin ▸ Subtype.coe_prop _, ?_⟩
  exact ((congrArg f hweights).trans (hf _)).trans
    (congrArg (point T hI x.1.1) (Subtype.ext hlin.symm))

end SpineCalculus
