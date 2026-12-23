/-
Tests for the state sums of shadowed polyhedra in modular categories.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence
import Canon.Lemmas.FurtherTheory.ShadowSingularEdge
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Choices
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.LinkStates
import Canon.Lemmas.FurtherTheory.ShadowStateSum.MultiplicitySums
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Sphere
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Polyhedron
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.RegionColours
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Regions
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Supplements.ShadowStateSum.SymmetricVectors
import Canon.Lemmas.QuantumSl2.GaussSum
import Canon.Lemmas.QuantumSl2.Modular
import Canon.Lemmas.QuantumSl2.SMatrix
import Canon.Lemmas.StatementNotions.ShadowCircles.OneCircle
import Canon.Lemmas.StatementNotions.ShadowLinks.LinkColours
import Canon.Lemmas.StatementNotions.ShadowLinks.OneVertexContraction
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Sanity

/-!
# Tests for state sums of shadowed polyhedra

The sum of a closed simple polyhedron does not depend on the orientations of the regions, on the
frame, on the objects that represent the colours and on the bases.  The sums of surfaces, of three
discs on a circle and of the suspended tetrahedral graph are computed in all modular categories, and
give the invariants of the 3-manifolds that bound the thickenings of these polyhedra.

For a polyhedron that ends at a link the sum depends on the colours of its components, not on the
frame, and a link that runs the other way has the dual colours.  It is computed for the unknot, for
two parallel circles, for the Hopf link and the unlink, and for a link whose shadow has one true
vertex.  In the theory of quantum `sl₂` the states are the colourings of the regions by
half-integers, and the sums of the unknot and of the Hopf link are quantum integers.  Without
multiplicities the states are the admissible colourings, and nothing is left to contract.
-/

namespace FurtherTheory.ShadowSanity

open CategoryTheory hiding ConnectedComponents SimpleClass
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex

universe w v u

/-! ### Independence of the choices -/

section Choices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}

/-- The colour of a triangle is that of its region. -/
theorem colours_faceColour {ι : Type*} (φ : Regions T.space → ι) (a : ι) :
    SimpleComplex.Colours φ (faceColour φ a) := fun t _ _ Y hY => by
  have h : t.centroid ℝ id ∈ discPoints T.space := by
    obtain ⟨_, x, hx, rfl⟩ := Y
    by_contra h
    exact (connectedComponentIn_eq_empty h).subset (hY.subset (mem_connectedComponentIn hx))
  rw [faceColour, dif_pos h]
  exact congrArg φ (Subtype.ext hY.symm)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} [IsFusion k C]
  {r : SimpleClass C → k}

/-- Turned round, a region has the dual colour, of the same root and dimension. -/
theorem exists_equiv_legObj {ι : Type*} {V : ι → C} {s : ι → k} (hθ : IsRibbon θ)
    (hr' : ∀ a, r (SimpleClass.dual k a) = r a) (e : SimpleClass C ≃ ι)
    (he : ∀ a, s (e a) = r a ∧ Nonempty (a.out ≅ V (e a))) (b : Bool) :
    ∃ f : SimpleClass C ≃ ι, ∀ a,
      (s (f a) = r a ∧ Nonempty (legObj SimpleClass.out (a, b) ≅ V (f a))) ∧
        ribbonScalarDim k θ (V (f a)) = ribbonScalarDim k θ a.out := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hd := fun a => (ribbonScalarDim_eq_of_iso k θ (he a).2.some).symm
  cases b
  · refine ⟨(SimpleClass.dual_involutive k).toPerm.trans e, fun a => ?_⟩
    obtain ⟨x⟩ := (he (SimpleClass.dual k a)).2
    obtain ⟨y⟩ := SimpleClass.nonempty_dual_out_iso k a ((a.out)ᘁ : C)
    exact ⟨⟨(he _).1.trans (hr' a), ⟨y.symm ≪≫ x⟩⟩, (hd _).trans (hθ.ribbonScalarDim_dual_out k a)⟩
  · exact ⟨e, fun a => ⟨he a, hd a⟩⟩

variable [DecidableEq E] (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
  (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out) (hr' : ∀ a, r (SimpleClass.dual k a) = r a)
  (ε ε' : T.RegionOrientation) (F F' : T.GermFrame) (g : Regions T.space → ℤ)

include hT hX hS

/-- The state sum over the colours of any representatives of the simple objects. -/
theorem shadowStateSum_eq_finsum {ι : Type*} {V : ι → C} {s : ι → k} (e : SimpleClass C ≃ ι)
    (he : ∀ a, s (e a) = r a ∧ Nonempty (a.out ≅ V (e a)))
    {c : (Regions T.space → ι) → Finset E → ι} (hc : ∀ φ, SimpleComplex.Colours φ (c φ)) :
    shadowStateSum hC r ε F g =
      ∑ᶠ φ, (∏ᶠ Y, ribbonScalarDim k θ (V (φ Y)) ^ regionEuler T Y.1 * s (φ Y) ^ g Y) *
        vertexEdgeFactor k θ V s ε' F' (c φ) := by
  choose f hf using exists_equiv_legObj hC.1.2 hr' e he
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have hS' := fun a : SimpleClass C => hS a.out inferInstance
  simp only [shadowStateSum_of_closed hC hr hr' _ _ _ _ hT hX, contraction_eq]
  refine SimpleComplex.finsum_vertexEdgeFactor_eq hT hX hC.1.2 (fun a => ?_) (fun a h => ?_) F F'
    (fun φ => colours_faceColour φ _) hc (fun Y => f (SimpleComplex.regionAgree ε ε' Y))
    (fun Y a => (hf _ a).1) (fun Y a => (hf _ a).2) _ g
  · rw [hr, twistScalar_smul_id k θ (hS' a)]
  · exact twistScalar_ne_zero k θ (hS' a) (by rw [← hr, h, zero_pow two_ne_zero])

/-- **The orientations of the regions and the frame do not matter.** -/
theorem shadowStateSum_eq_of_frames : shadowStateSum hC r ε F g = shadowStateSum hC r ε' F' g := by
  have h := fun ε F => shadowStateSum_eq_finsum hT hX hC hS hr hr' ε ε' F F' g (Equiv.refl _)
    (fun a => ⟨rfl, ⟨Iso.refl a.out⟩⟩) fun φ => colours_faceColour φ (SimpleClass.unit k C)
  rw [h, h]

/-- **The objects that represent the colours do not matter**: for every family `V` of
representatives of the simple objects the sum is the shadow state sum of the family. -/
theorem shadowStateSum_eq_of_isColourFamily {ι : Type*} {V : ι → C} (hV : IsColourFamily V)
    {s : ι → k} (hs : ∀ i a, Nonempty (a.out ≅ V i) → s i = r a)
    {region : Finset E → Regions T.space} (hregion : ∀ t ∈ T.faces, t.card = 3 →
      (region t).1 = regionAt T.space (t.centroid ℝ id)) :
    shadowStateSum hC r ε F g =
      SimplicialComplex.shadowStateSum k θ V s ε' F' region (fun Y => regionEuler T Y.1) g := by
  choose e he hu using fun a : SimpleClass C => hV.2.2 a.out inferInstance
  have hb : Function.Bijective e := by
    refine ⟨fun a b hab => SimpleClass.eq_of_nonempty_out_iso ?_, fun i => ?_⟩
    · exact ⟨(he a).some ≪≫ eqToIso (congrArg V hab) ≪≫ (he b).some.symm⟩
    · have := hV.2.1 i
      exact ⟨SimpleClass.mk (V i), (hu _ i (SimpleClass.nonempty_out_mk_iso (V i))).symm⟩
  exact shadowStateSum_eq_finsum hT hX hC hS hr hr' ε ε' F F' g (Equiv.ofBijective e hb)
    (fun a => ⟨hs _ _ (he a), he a⟩) fun φ t ht h3 Y hY =>
      congrArg φ (Subtype.ext ((hregion t ht h3).trans hY.symm))

end Choices

section Bases

open ShadowFrames

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] (hθ : IsRibbon θ) {ι : Type*}
  {V : ι → C}

/-- The dual vectors pair with the basis as the identity matrix. -/
theorem germPairing_dualVector {x y z : ι × Bool} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (multiplicitySpace V x y z)) (i j : κ) :
    germPairing k hθ V (b j) (dualVector k hθ V b i) = if j = i then 1 else 0 := by
  obtain ⟨b', -, hb'⟩ := Shadow.exists_dual_multiplicityPairing V k θ b
  rw [germPairing_eq, dualVector_eq, dualGermVector_eq V k θ b i (hb' i)]
  exact (hb' i (b' i)).2 rfl j

/-- **The bases do not matter**: any dual families of vectors at the two ends of the singular edges
give the contraction. -/
theorem contraction_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} (r : ι → k) (ε : T.RegionOrientation) (F : T.GermFrame)
    (col : Finset E → ι) [Fintype (FirstEnds F)] [Fintype (Nodes T)]
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {κ : FirstEnds F → Type*} [∀ e, Fintype (κ e)] (b : ∀ e, κ e → firstSpace V ε F col e)
    (b' : ∀ e, κ e → secondSpace V ε F col e)
    (hb : ∀ e, TensorNetwork.IsDualPair (edgeForm k θ V ε F col e) (b e) (b' e)) :
    contraction k hθ V r ε F col = ∑ p : ∀ e, κ e, ∏ n, nodeValue k θ V ε F col
      (germVectorOf k V r ε F col (fun e => b e (p e)) fun e => b' e (p e)) n :=
  (contraction_eq ..).trans (vertexEdgeFactor_eq_sum hval b b' hb)

end Bases

/-! ### Closed surfaces -/

/-- The region of a polyhedron without singular points has the Euler characteristic of the
polyhedron. -/
theorem regionEuler_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SimplicialComplex ℝ E) : regionEuler T T.space = T.eulerChar :=
  finsum_comp_equiv (f := fun s : T.faces => (-1 : ℤ) ^ ((s : Finset E).card + 1))
    (Equiv.subtypeEquivRight fun _ => and_iff_left_of_imp centroid_mem_space)

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hC : IsModular k θ) {r : SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)

/-- Without singular edges there is nothing to contract. -/
theorem contraction_of_no_singular {ι : Type*} (hθ : IsRibbon θ) (V : ι → C) (r : ι → k)
    (ε : T.RegionOrientation) (F : T.GermFrame) (h : ∀ w x, ¬T.IsSingularEdge w x)
    (col : Finset E → ι) : contraction k hθ V r ε F col = 1 := by
  have : IsEmpty (FirstEnds F) := ⟨fun e => h _ _ e.2.1⟩
  have hb : ∀ w, T.branches w = ∅ := fun w => Set.eq_empty_iff_forall_notMem.2 fun x => h w x
  have h2 : IsEmpty {w // (T.branches w).ncard = 2} := ⟨fun w => by simpa [hb] using w.2⟩
  have h4 : IsEmpty {w // (T.branches w).ncard = 4} := ⟨fun w => by simpa [hb] using w.2⟩
  rw [contraction, finsum_unique, finprod_of_isEmpty, finprod_of_isEmpty, one_mul]

/-- A closed connected surface of gleam `n / 2` has in every modular category the sum of
`dim ^ χ * r ^ n` over the simple objects, however it is triangulated. -/
theorem shadowStateSum_surface (hfin : T.faces.Finite) (hT : discPoints T.space = T.space)
    (hc : IsPreconnected T.space) (ε : T.RegionOrientation) (F : T.GermFrame)
    (g : Regions T.space → ℤ) (Y : Regions T.space) : shadowStateSum hC r ε F g =
      ∑ᶠ a : SimpleClass C, ribbonScalarDim k θ a.out ^ T.eulerChar * r a ^ g Y := by
  let u := uniqueRegion hT hc Y
  have hX : IsClosedPLSimplePolyhedron T.space := by
    obtain ⟨_, x, hx, -⟩ := Y
    exact ⟨⟨x, hx.1⟩, ⟨T, hfin, rfl⟩, fun y hy => .inl (hT.symm.subset hy).2⟩
  simp only [shadowStateSum_of_closed hC hr hr' _ _ _ _ hfin hX, mul_one, finprod_unique,
    contraction_of_no_singular _ _ _ _ _ (not_isSingularEdge_of_discPoints_eq hT)]
  rw [← finsum_comp_equiv (Equiv.funUnique (Regions T.space) (SimpleClass C)).symm]
  refine finsum_congr fun a => ?_
  rw [coe_region_eq_space hT hc, regionEuler_space]
  rfl

open TetrahedralSphere in
/-- The boundary of a tetrahedron with gleam `n / 2`: in every modular category, for every
orientation and frame, the sum of `dim ^ 2 * r ^ n`. -/
theorem shadowStateSum_sphere (ε : sphere.RegionOrientation) (F : sphere.GermFrame) (n : ℤ) :
    shadowStateSum hC r ε F (fun _ => n) =
      ∑ᶠ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 * r a ^ n := by
  have hfin : sphere.faces.Finite := CoordinateSurface.finite_faces _
  rw [shadowStateSum_surface hC hr hr' hfin discPoints_sphere isPreconnected_sphere ε F _
      sphereRegion,
    show sphere.eulerChar = 2 by
      rw [eulerChar, finsum_faces_sphere fun m => (-1 : ℤ) ^ (m + 1)]; norm_num]
  simp only [zpow_ofNat]

open TetrahedralSphere in
/-- Spheres of gleam `0`, `1` and `-1` in a modular category: multiplied by `Δ ^ σ * D ^ (-σ - χ)`
for the signatures `0`, `1` and `-1` of their disc bundles, their sums are the invariants `1` of
`S² × S¹` and `D⁻¹` of the 3-sphere. -/
theorem sphere_normalised [IsAlgClosed k] {D : k} (hD : D ^ 2 = premodularDim k θ)
    (ε : sphere.RegionOrientation) (F : sphere.GermFrame) :
    TensorCat.gaussSum k θ (-1) ^ (0 : ℤ) * D ^ (-0 - 2 : ℤ) *
        shadowStateSum hC r ε F (fun _ => 0) = 1 ∧
      gaussSum k θ (-1) ^ (1 : ℤ) * D ^ (-1 - 2 : ℤ) * shadowStateSum hC r ε F (fun _ => 2) =
        D⁻¹ ∧
      gaussSum k θ (-1) ^ (-1 : ℤ) * D ^ (1 - 2 : ℤ) * shadowStateSum hC r ε F (fun _ => -2) =
        D⁻¹ := by
  have hD0 : D ≠ 0 := fun h => hC.premodularDim_ne_zero k (by rw [← hD, h, zero_pow two_ne_zero])
  have hΔ := hC.gaussSum_mul_gaussSum k
  rw [← hD] at hΔ
  have hp : premodularDim k θ = ∑ᶠ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 := if_pos hC.1
  have hg : ∀ e : ℤˣ, TensorCat.gaussSum k θ e = ∑ᶠ a : SimpleClass C,
      ribbonScalarDim k θ a.out ^ 2 * r a ^ (2 * (e : ℤ)) := fun e => by
    rw [TensorCat.gaussSum, if_pos hC.1]
    refine finsum_congr fun a => ?_
    rw [← hr, zpow_mul, mul_comm, zpow_ofNat]
  have h1 := hg 1
  have h2 := hg (-1)
  simp only [Units.val_one, Units.val_neg, mul_one, mul_neg] at h1 h2
  have h0 : TensorCat.gaussSum k θ (-1) ≠ 0 := fun h =>
    pow_ne_zero 2 hD0 (by rw [← hΔ, h, mul_zero])
  have e3 : D ^ (-1 - 2 : ℤ) = (D ^ 3)⁻¹ := by rw [← zpow_natCast, ← zpow_neg]; norm_num
  have e2 : D ^ (-0 - 2 : ℤ) = (D ^ 2)⁻¹ := by rw [← zpow_natCast, ← zpow_neg]; norm_num
  simp only [shadowStateSum_sphere hC hr hr', ← h1, ← h2, zpow_zero, mul_one, ← hp, ← hD, e2, e3,
    one_mul, zpow_one, zpow_neg_one, show (1 - 2 : ℤ) = -1 from rfl]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    linear_combination hΔ
  · field_simp

open TetrahedralSphere QuantumSl2.FundamentalQuotient in
/-- Quantum `sl₂` at a root of unity `s` of order `16`, with simple objects of dimensions `1`, `√2`
and `1`: the spheres of gleam `0`, `1` and `-1` have the sums `4`, `2 s³` and `2 s⁻³`. -/
theorem shadowStateSum_sphere_quantumSl2 {k : Type} [Field k] {s : kˣ}
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    {r : SimpleClass (QuantumSl2.FundamentalQuotient s) → k}
    (hr : ∀ a, r a ^ 2 = twistScalar k (twist s) a.out)
    (hr' : haveI := (isModular_twist_four hs).1.1; ∀ a, r (SimpleClass.dual k a) = r a)
    (ε : sphere.RegionOrientation) (F : sphere.GermFrame) :
    shadowStateSum (isModular_twist_four hs) r ε F (fun _ => 0) = 4 ∧
      shadowStateSum (isModular_twist_four hs) r ε F (fun _ => 2) = 2 * (s : k) ^ 3 ∧
        shadowStateSum (isModular_twist_four hs) r ε F (fun _ => -2) = 2 * ((s : k) ^ 3)⁻¹ := by
  have hC := isModular_twist_four hs
  have hg : ∀ e : ℤˣ, shadowStateSum hC r ε F (fun _ => 2 * (e : ℤ)) =
      TensorCat.gaussSum k (twist s) e := fun e => by
    rw [shadowStateSum_sphere hC hr hr', TensorCat.gaussSum, if_pos hC.1]
    refine finsum_congr fun a => ?_
    rw [← hr, zpow_mul, mul_comm, zpow_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [shadowStateSum_sphere hC hr hr', ← premodularDim_twist_four hs, premodularDim, if_pos hC.1,
      premodularDimAux]
    simp
  · simpa [gaussSum_twist_four hs] using hg 1
  · simpa [gaussSum_twist_four hs] using hg (-1)

end Surface

/-! ### Three discs on a circle -/

section ThreeDiscs

open ThreeDiscs SpineModels

/-- The barycentre of a face is the mean of its vertices. -/
theorem centroid_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {T : SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ T.faces) : s.centroid ℝ id = (s.card : ℝ)⁻¹ • ∑ y ∈ s, y := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ (T.nonempty_of_mem_faces hs)), Finset.smul_sum]
  rfl

/-- Each of three discs on a circle has the Euler characteristic `1`. -/
theorem regionEuler_threeDiscs (Y : Regions threeDiscs.space) :
    regionEuler threeDiscs Y.1 = 1 := by
  obtain ⟨i, rfl⟩ := regionsEquiv.symm.surjective Y
  have h := finsum_faces_openDisc (fun n => (-1 : ℤ) ^ (n + 1)) i
  rw [regionsEquiv_symm_apply, regionEuler]
  refine (finsum_subtype_eq_finsum_cond (f := fun s : Finset (Fin 5 → ℝ) =>
    (-1 : ℤ) ^ (s.card + 1)) _).trans (Eq.trans (finsum_congr fun s => ?_)
      (h.trans (by fin_cases i <;> norm_num)))
  exact finsum_congr_Prop (propext (and_congr_right fun hs => by rw [centroid_eq hs])) fun _ => rfl

/-- The colour of a triangle of three discs is that of its disc. -/
theorem faceColour_threeDiscs {ι : Type*} (φ : Regions threeDiscs.space → ι) (a : ι)
    {t : Finset (Fin 5 → ℝ)} (ht : t ∈ threeDiscs.faces) (hc : t.card = 3) :
    faceColour φ a t = φ (regionsEquiv.symm (discOf t)) := by
  refine colours_faceColour φ a t ht hc _ ?_
  rw [regionsEquiv_symm_apply, centroid_eq ht, hc]
  exact (regionAt_eq_openDisc ((barycentre_mem_openDisc_iff ht hc _).2 rfl)).symm

/-- Each edge of three discs on a circle lies in two triangles. -/
theorem space_boundary_threeDiscs : (threeDiscs.boundary 2).space = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨_, ⟨-, _, hu', -, h2, w, -, hw⟩, -⟩ := mem_space_iff.1 hx
  obtain ⟨u, hu, rfl⟩ := mem_faces.1 hu'
  rw [Finset.card_image_of_injective _ corner_injective] at h2
  obtain ⟨s, t, hst, hs, ht⟩ := (by decide +kernel : ∀ u, IsCell u → u.card = 2 →
    ∃ s t, s ≠ t ∧ (IsCell s ∧ u ⊆ s ∧ s.card = 3) ∧ IsCell t ∧ u ⊆ t ∧ t.card = 3) u hu h2
  have h := fun v (hv : IsCell v ∧ u ⊆ v ∧ v.card = 3) => hw (v.image corner)
    ⟨image_mem_faces.2 hv.1, Finset.image_subset_image hv.2.1,
      (Finset.card_image_of_injective _ corner_injective).trans hv.2.2⟩
  exact hst (Finset.image_injective corner_injective ((h s hs).trans (h t ht).symm))

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
  {r : SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a) (ε : threeDiscs.RegionOrientation)
  (F : threeDiscs.GermFrame)

/-- **Three discs on a circle** of gleams `g i / 2`: along the circle the colours `a`, `b` and `c`
contract to the dimension of the space of vectors in their product. -/
theorem shadowStateSum_threeDiscs (hS : ∀ X : C, Simple X → IsSimpleObject k X) (g : Fin 3 → ℤ) :
    shadowStateSum hC r ε F (g ∘ regionsEquiv) = ∑ᶠ (b : SimpleClass C) (c : SimpleClass C)
      (a : SimpleClass C), ribbonScalarDim k θ a.out * r a ^ g 0 *
        (ribbonScalarDim k θ b.out * r b ^ g 1) * (ribbonScalarDim k θ c.out * r c ^ g 2) *
          (Module.finrank k (𝟙_ C ⟶ a.out ⊗ (b.out ⊗ c.out)) : k) := by
  have := hC.1.1
  have := hC.2.1
  choose f hf using exists_equiv_legObj hC.1.2 hr' (Equiv.refl _) fun a => ⟨rfl, ⟨Iso.refl a.out⟩⟩
  refine Eq.trans ?_ (finsum_fin_three fun a b c : SimpleClass C =>
    ribbonScalarDim k θ a.out * r a ^ g 0 * (ribbonScalarDim k θ b.out * r b ^ g 1) *
      (ribbonScalarDim k θ c.out * r c ^ g 2) *
        (Module.finrank k (𝟙_ C ⟶ a.out ⊗ (b.out ⊗ c.out)) : k))
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have hS' := fun a : SimpleClass C => hS a.out inferInstance
  let s : Fin 3 → Bool := fun i =>
    decide (ε.toFun ![corner 0, corner 1, corner (![2, 3, 4] i)] = 1)
  have hcol : ∀ (φ : Regions threeDiscs.space → SimpleClass C) i,
      germLeg ε (faceColour φ (SimpleClass.unit k C)) (corner 0) (corner 1)
        (corner (![2, 3, 4] i)) = (φ (regionsEquiv.symm i), s i) := fun φ i => by
    have ht : ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)).image corner =
        {corner 0, corner 1, corner (![2, 3, 4] i)} := by simp [Finset.image_insert]
    have hd := (by decide +kernel : ∀ i : Fin 3, IsCell {0, 1, ![2, 3, 4] i} ∧
      ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)).card = 3 ∧
      (if 3 ∈ ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)) then 1 else
        if 4 ∈ ({0, 1, ![2, 3, 4] i} : Finset (Fin 5)) then 2 else 0) = i) i
    rw [germLeg, ← ht, faceColour_threeDiscs φ _ (image_mem_faces.2 hd.1)
      (by rw [Finset.card_image_of_injective _ corner_injective, hd.2.1]), discOf]
    simp only [Finset.mem_image, corner_injective.eq_iff, exists_eq_right, hd.2.2]
    rfl
  refine (shadowStateSum_of_boundary hC hr hr' ε F _ _ space_boundary_threeDiscs).trans ?_
  refine finsum_eq_of_bijective (fun φ i => f (s i) (φ (regionsEquiv.symm i)))
    ((regionsEquiv.arrowCongr (Equiv.refl _)).trans
      (Equiv.piCongrRight fun i => f (s i))).bijective fun φ => ?_
  congr 1
  · refine Eq.trans ?_ (Fin.prod_univ_three fun i => ribbonScalarDim k θ
      (f (s i) (φ (regionsEquiv.symm i))).out * r (f (s i) (φ (regionsEquiv.symm i))) ^ g i)
    rw [← finprod_eq_prod_of_fintype]
    refine finprod_eq_of_bijective _ regionsEquiv.bijective fun Y => ?_
    rw [regionEuler_threeDiscs, zpow_one, (hf _ _).1.1, (hf _ _).2, Equiv.symm_apply_apply]
    rfl
  · rw [contraction_eq, vertexEdgeFactor_eq_finrank hC.1.2 (fun a => ?_) (fun a h => ?_)
      fun s hs t ht hs3 ht3 hst => ?_]
    · have h0 := hcol φ 0
      have h1 := hcol φ 1
      have h2 := hcol φ 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      rw [h0, h1, h2]
      congr 1
      exact (Linear.homCongr k (Iso.refl _) ((hf _ _).1.2.some ⊗ᵢ ((hf _ _).1.2.some ⊗ᵢ
        (hf _ _).1.2.some))).finrank_eq
    · rw [hr, twistScalar_smul_id k θ (hS' a)]
    · exact twistScalar_ne_zero k θ (hS' a) (by rw [← hr, h, zero_pow two_ne_zero])
    · rw [faceColour_threeDiscs φ _ hs hs3, faceColour_threeDiscs φ _ ht ht3, hst]

/-- Three discs on a circle of gleams `0`, a shadow of the connected sum of two copies of `S² × S¹`:
times `D ^ (-χ)` for the characteristic `χ = 3` the sum is `D`. -/
theorem shadowStateSum_threeDiscs_zero (hS : ∀ X : C, Simple X → IsSimpleObject k X) :
    shadowStateSum hC r ε F (fun _ => 0) = premodularDim k θ ^ 2 := by
  have := hC.1.1
  have := hC.2.1
  have := Fintype.ofFinite (SimpleClass C)
  have hd := fun b c : SimpleClass C => finsum_ribbonScalarDim_mul_finrank hC hS (b.out ⊗ c.out)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have := hC.1.1.monoidalPreadditiveB
  simp only [hC.1.2.1.ribbonScalarDim_tensor k hu] at hd
  refine (shadowStateSum_threeDiscs hC hr hr' ε F hS 0).trans ?_
  simp only [Pi.zero_apply, zpow_zero, mul_one, finsum_eq_sum_of_fintype] at hd ⊢
  rw [hC.1.premodularDim_eq_sum, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  have h := congrArg (ribbonScalarDim k θ b.out * ribbonScalarDim k θ c.out * ·) (hd b c)
  simp only [Finset.mul_sum] at h
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans ?_) <;> ring

variable [IsAlgClosed k]

/-- **Lens spaces.**  Three discs on a circle of gleams `1`, `m - 1` and `n - 1` have the surgery
sum of the Hopf link with the framings `m` and `n`. -/
theorem shadowStateSum_threeDiscs_hopf (m n : ℤ) :
    shadowStateSum hC r ε F (![2, 2 * (m - 1), 2 * (n - 1)] ∘ regionsEquiv) =
      ∑ᶠ (b : SimpleClass C) (c : SimpleClass C),
        ribbonScalarDim k θ b.out * twistScalar k θ b.out ^ m *
          (ribbonScalarDim k θ c.out * twistScalar k θ c.out ^ n) * sMatrix k θ b c := by
  have := hC.1.1
  have := hC.2.1
  have := Fintype.ofFinite (SimpleClass C)
  have h0 := fun a => twistScalar_out_ne_zero k θ a
  have hd := fun b c : SimpleClass C => finsum_twistScalar_mul_finrank hC b c
  have hz : ∀ a (m : ℤ), r a ^ (2 * (m - 1)) * twistScalar k θ a.out = twistScalar k θ a.out ^ m :=
    fun a m => by rw [zpow_mul, zpow_ofNat, hr, zpow_sub_one₀ (h0 a), inv_mul_cancel_right₀ (h0 a)]
  rw [shadowStateSum_threeDiscs hC hr hr' ε F
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X]
  simp only [finsum_eq_sum_of_fintype, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_ofNat, hr] at hd ⊢
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← hz b, ← hz c]
  generalize r b ^ (2 * (m - 1)) = x
  generalize r c ^ (2 * (n - 1)) = y
  have h := congrArg (ribbonScalarDim k θ b.out * x * (ribbonScalarDim k θ c.out * y) * ·) (hd b c)
  simp only [Finset.mul_sum] at h
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans ?_) <;> ring

/-- Three discs on a circle of gleams `1`, `-1` and `-1`, a shadow of the 3-sphere: times `D ^ (-χ)`
for the characteristic `χ = 3` the sum is `D⁻¹`. -/
theorem shadowStateSum_threeDiscs_sphere :
    shadowStateSum hC r ε F (![2, -2, -2] ∘ regionsEquiv) = premodularDim k θ := by
  have := hC.1.1
  have := hC.2.1
  have := Fintype.ofFinite (SimpleClass C)
  classical
  have h := hC.1.2.sum_ribbonScalarDim_mul_sMatrix k (hC.isUnit_det_sMatrix k)
  refine (shadowStateSum_threeDiscs_hopf hC hr hr' ε F 0 0).trans ?_
  simp only [finsum_eq_sum_of_fintype, zpow_zero, mul_one]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans ((Fintype.sum_ite_eq' (SimpleClass.unit k C)
    fun c => ribbonScalarDim k θ c.out * premodularDim k θ).trans ?_)
  · rw [← mul_ite_zero, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [ribbonScalarDim_unit_out k θ hC.1.2.1, one_mul]

end ThreeDiscs

/-! ### The suspended tetrahedral graph -/

open SuspendedTetrahedron in
/-- **Two true vertices.**  The suspended tetrahedral graph with gleams `0` is a shadow of the
connected sum of three copies of `S² × S¹`: times `D ^ (-χ)` for the characteristic `χ = 4` the sum
is `D ^ 2`. -/
theorem shadowStateSum_suspendedGraph {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k]
    [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    {r : SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
    (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)
    (ε : suspendedGraph.RegionOrientation) (F : suspendedGraph.GermFrame) :
    shadowStateSum hC r ε F (fun _ => 0) = premodularDim k θ ^ 3 := by
  have hT : suspendedGraph.faces.Finite := SpineModels.finite_faces_realise _
  have hX := isClosedPLSimplePolyhedron_suspendedGraph
  let region : Finset (Fin 6 → ℝ) → Regions suspendedGraph.space :=
    faceColour id (regionsEquiv.symm 0)
  have hregion : ∀ t ∈ suspendedGraph.faces, t.card = 3 →
      (region t).1 = regionAt suspendedGraph.space (t.centroid ℝ id) := fun t ht h3 =>
    congrArg Subtype.val (colours_faceColour id _ t ht h3
      ⟨_, _, SimpleComplex.centroid_mem_discPoints hT hX ht h3, rfl⟩ rfl)
  have hχ : ∀ Y : Regions suspendedGraph.space, regionEuler suspendedGraph Y.1 = 1 := fun Y =>
    (finsum_subtype_eq_finsum_cond (f := fun s : Finset (Fin 6 → ℝ) => (-1 : ℤ) ^ (s.card + 1))
      _).trans ((finsum_faces_region (fun n => (-1 : ℤ) ^ (n + 1)) Y).trans (by norm_num))
  have h0 : ∀ a, r a ≠ 0 := fun a h => twistScalar_ne_zero k θ
    (hS (SimpleClass.out a) inferInstance) (by rw [← hr, h, zero_pow two_ne_zero])
  have := hC.1.1
  have := hC.2.1
  have := Fintype.ofFinite (SimpleClass C)
  rw [shadowStateSum_eq_finsum hT hX hC hS hr hr' ε (regionOrientation isListed_suspendedGraph) F F
    _ (Equiv.refl _) (fun a => ⟨rfl, ⟨Iso.refl a.out⟩⟩) (c := fun φ t => φ (region t))
    fun φ t ht h3 Y hY => congrArg φ (Subtype.ext ((hregion t ht h3).trans hY.symm)),
    hC.1.premodularDim_eq_sum]
  simp only [hχ, zpow_one, zpow_zero, mul_one]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  exact finsum_regions hC.1.2 (fun a => by rw [hr, twistScalar_smul_id k θ (hS _ inferInstance)]) h0
    SimpleClass.homOrthogonal_out
    (fun a => exists_eq_smul_id_of_surjective_algebraMap (hS a.out inferInstance).2)
    (nonempty_decomposition_out k) SimpleClass.id_out_ne_zero hregion F

/-! ### Shadows that end at a coloured link -/

section Links

open StatementNotions StatementNotions.ShadowCircles StatementNotions.ShadowLinks SpineModels

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
  (hS : ∀ X : C, Simple X → IsSimpleObject k X) {r : SimpleClass C → k}
  (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)

/-- A disc has one region. -/
theorem isRegionTable_disc : IsRegionTable (n := 4) {{0, 1, 2}} (fun _ => ())
    fun _ => [{0, 1, 2}] := by
  constructor <;> decide

/-- **The unknot** with the colour `x`.  Its shadow is a disc, and for the gleam `n / 2` the sum is
`dim x * v ^ (n / 2)`, with `v` the twist of `x`. -/
theorem shadowStateSum_unknot (ε : (listed (n := 4) {{0, 1, 2}}).RegionOrientation)
    (F : (listed (n := 4) {{0, 1, 2}}).GermFrame) (n : ℤ) (x : SimpleClass C) :
    shadowStateSum hC r ε F (fun _ => n) (fun _ => x) = ribbonScalarDim k θ x.out * r x ^ n := by
  have hT := isRegionTable_disc
  have hsing : ∀ w y, ¬(listed (n := 4) {{0, 1, 2}}).IsSingularEdge w y := fun w y h => by
    obtain ⟨i, j, -, -, h⟩ := ((isListed_listed _).isSingularEdge_iff hT.card_eq w y).1 h
    revert i j
    decide
  have hχ : ∀ Y, regionEuler (listed (n := 4) {{0, 1, 2}}) (Y : Regions (listed _).space).1 = 1 :=
    fun Y => by
      have h := hT.two_mul_regionEuler Y
      rw [(by decide : ∀ r, (∑ t ∈ ({{0, 1, 2}} : Finset (Finset (Fin 4))) with () = r,
        (2 - ((t.powersetCard 2).filter fun u => ShadowLinks.degree {{0, 1, 2}} u = 2).card : ℤ)) =
          2)] at h
      omega
  let u := hT.regionsEquiv.unique
  have e : linkStates (listed (n := 4) {{0, 1, 2}}) (fun _ => x) = {fun _ => x} := by
    ext φ
    obtain ⟨ψ, rfl⟩ : ∃ ψ : Unit → SimpleClass C, ψ ∘ hT.regionsEquiv = φ :=
      ⟨φ ∘ hT.regionsEquiv.symm, by ext; simp⟩
    rw [hT.mem_linkStates_iff, Set.mem_singleton_iff]
    refine ⟨fun h => ?_, fun h t _ i _ _ => congrFun h (hT.regionsEquiv.symm ())⟩
    exact funext fun _ => h {0, 1, 2} (by decide) 0 (by decide)
      ((corner_mem_boundary_iff hT.card_eq).2 ⟨1, by decide⟩)
  rw [shadowStateSum, e, finsum_mem_singleton, contraction_of_no_singular _ _ _ _ _ hsing]
  simp only [hχ, zpow_one, finprod_unique, mul_one]

/-- The triangles of an annulus between the circles `0 1 2` and `3 4 5`. -/
abbrev annulusTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}}

/-- An annulus has one region. -/
theorem isRegionTable_annulus : IsRegionTable annulusTriangles (fun _ => ())
    fun _ => [{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] := by
  constructor <;> decide +kernel

/-- A point on one of the two boundary circles of an annulus. -/
noncomputable def annulusPoint (i : Fin 2) : ((listed annulusTriangles).boundary 2).space :=
  ⟨corner (![0, 3] i), (corner_mem_boundary_iff isRegionTable_annulus.card_eq).2
    ⟨![1, 4] i, (by decide +kernel : ∀ i, ![(0 : Fin 6), 3] i ≠ ![1, 4] i ∧
      ShadowLinks.degree annulusTriangles {![0, 3] i, ![1, 4] i} = 1) i⟩⟩

open Classical in
/-- **Two parallel circles** in `S² × S¹` with the colours `x` and `y`.  Their shadow is an annulus
between them.  They run as its boundary, so there is a state if and only if `x` is `y`. -/
theorem shadowStateSum_annulus (ε : (listed annulusTriangles).RegionOrientation)
    (F : (listed annulusTriangles).GermFrame) {x y : SimpleClass C}
    {b : ConnectedComponents ((listed annulusTriangles).boundary 2).space → SimpleClass C}
    (hx : b (annulusPoint 0) = x) (hy : b (annulusPoint 1) = y) :
    shadowStateSum hC r ε F (fun _ => 0) b = if x = y then 1 else 0 := by
  have hT := isRegionTable_annulus
  have hsing : ∀ w y, ¬(listed annulusTriangles).IsSingularEdge w y := fun w y h => by
    obtain ⟨i, j, -, -, h⟩ := ((isListed_listed _).isSingularEdge_iff hT.card_eq w y).1 h
    revert i j
    decide +kernel
  have hχ : ∀ Y, regionEuler (listed annulusTriangles) (Y : Regions (listed _).space).1 = 0 :=
    fun Y => by
      have h := hT.two_mul_regionEuler Y
      rw [(by decide +kernel : ∀ r, (∑ t ∈ annulusTriangles with () = r, (2 - ((t.powersetCard
        2).filter fun u => ShadowLinks.degree annulusTriangles u = 2).card : ℤ)) = 0)] at h
      omega
  have hφ : ∀ ψ : Unit → SimpleClass C, ψ ∘ hT.regionsEquiv ∈ linkStates (listed _) b ↔
      ψ () = x ∧ ψ () = y := fun ψ => by
    rw [hT.mem_linkStates_iff, ← hx, ← hy]
    refine ⟨fun h => ⟨h {0, 1, 3} (by decide) 0 (by decide) _,
      h {0, 1, 3} (by decide) 3 (by decide) _⟩, fun h t _ i _ hi => ?_⟩
    rcases (by decide +kernel : ∀ i, (i = 0 ∨ ShadowLinks.degree annulusTriangles {i, 0} = 1) ∨
      (i = 3 ∨ ShadowLinks.degree annulusTriangles {i, 3} = 1)) i with h' | h'
    · exact h.1.trans (congrArg b (mk_corner_eq_mk_corner hT.card_eq h' hi _).symm)
    · exact h.2.trans (congrArg b (mk_corner_eq_mk_corner hT.card_eq h' hi _).symm)
  let u := hT.regionsEquiv.unique
  have e : linkStates (listed annulusTriangles) b = if x = y then {fun _ => x} else ∅ := by
    ext φ
    obtain ⟨ψ, rfl⟩ : ∃ ψ : Unit → SimpleClass C, ψ ∘ hT.regionsEquiv = φ :=
      ⟨φ ∘ hT.regionsEquiv.symm, by ext; simp⟩
    rw [hφ]
    split_ifs with h
    · rw [← h, and_self, Set.mem_singleton_iff]
      exact ⟨fun h => funext fun _ => h, fun h => congrFun h (hT.regionsEquiv.symm ())⟩
    · exact ⟨fun h' => h (h'.1.symm.trans h'.2), fun h => h.elim⟩
  rw [shadowStateSum, e]
  split_ifs with h
  · rw [finsum_mem_singleton, contraction_of_no_singular _ _ _ _ _ hsing]
    simp [hχ]
  · exact finsum_mem_empty

section HopfLink

variable (F : (listed HopfLink.triangles).GermFrame) {x y : SimpleClass C}
  {b : ConnectedComponents ((listed HopfLink.triangles).boundary 2).space → SimpleClass C}
  (hx : b (HopfLink.point 0) = x) (hy : b (HopfLink.point 1) = y)

include hS hx hy

/-- A disc with two annuli on its boundary circle, of the gleams `g i / 2`. -/
theorem shadowStateSum_discWithAnnuli (g : Fin 3 → ℤ) :
    shadowStateSum hC r HopfLink.isOrientationTable.orientation F
      (g ∘ HopfLink.isRegionTable.regionsEquiv) b = ∑ᶠ a : SimpleClass C,
        ribbonScalarDim k θ a.out * (r a ^ g 0 * r x ^ g 1 * r y ^ g 2) *
          Module.finrank k (𝟙_ C ⟶ a.out ⊗ x.out ⊗ y.out) := by
  have hT := HopfLink.isRegionTable
  have := hC.1.1
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h' := twist_eq_and_root_ne_zero hS hr
  have h01 := (HopfLink.isSingularEdge_iff 0 1).2 (by decide)
  have hw : OnCircleEdge (listed HopfLink.triangles) (corner 0) := fun y hy => by
    induction hy with
    | refl => exact (HopfLink.circle h01).2
    | tail _ h _ => exact (HopfLink.circle (ShadowFrames.isSingularEdge_symm h)).2
  rw [shadowStateSum, HopfLink.linkStates_eq, hx, hy, finsum_mem_range fun a a' h => congrFun
    (hT.regionsEquiv.surjective.injective_comp_right h) 0]
  refine finsum_congr fun a => ?_
  set φ : Fin 3 → SimpleClass C := ![a, x, y]
  have hcol := fun t ht => hT.faceColour_eq φ (SimpleClass.unit k C) (t := t) ht
  have hl := fun l => HopfLink.germLeg_eq hcol l
  have h := contraction_of_circle (F := F) (ε := HopfLink.isOrientationTable.orientation) hC.1.2
    (fun a => (h' a).1) (fun a => (h' a).2) (finite_faces_listed _)
    (fun _ _ _ => hT.eq_of_sameCorner hcol) HopfLink.keepsSheets h01 hw
    (fun w x h => (HopfLink.circle h).1) (p := fun l => corner (![2, 3, 6] l))
    (corner_injective.comp (by decide)) HopfLink.isOrderedFace
  rw [h, hl, hl, hl]
  congr 1
  rw [finprod_eq_of_bijective (g := fun i => ribbonScalarDim k θ (φ i).out ^ (![1, 0, 0] i : ℤ) *
    r (φ i) ^ g i) _ hT.regionsEquiv.bijective fun Y => by
      rw [HopfLink.regionEuler_eq]; rfl, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]
  simp [Fin.prod_univ_three, φ]

/-- **The Hopf link** with the colours `x` and `y`.  For the gleams `1`, `-1` and `-1` the sum is
the entry of the S-matrix at `x` and `y`. -/
theorem shadowStateSum_hopfLink [IsAlgClosed k] :
    haveI := hC.1.1
    shadowStateSum hC r HopfLink.isOrientationTable.orientation F
      (![2, -2, -2] ∘ HopfLink.isRegionTable.regionsEquiv) b = sMatrix k θ x y := by
  have := hC.1.1
  have h0 := fun a => (twist_eq_and_root_ne_zero hS hr a).2
  have key := finsum_twistScalar_mul_finrank hC x y
  simp only [← hr] at key
  rw [shadowStateSum_discWithAnnuli hC hS hr hr' F hx hy]
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (h0 x)) (pow_ne_zero 2 (h0 y)))
    (Eq.trans ?_ key)
  refine (mul_finsum _ _).trans (finsum_congr fun a => ?_)
  have h1 := h0 x
  have h2 := h0 y
  simp only [Matrix.cons_val, zpow_neg, zpow_ofNat]
  field_simp

/-- **The unlink** of two components with the colours `x` and `y` has the same shadow with the
gleams `0`, and the sum is `dim x * dim y`. -/
theorem shadowStateSum_unlink :
    shadowStateSum hC r HopfLink.isOrientationTable.orientation F (fun _ => 0) b =
      ribbonScalarDim k θ x.out * ribbonScalarDim k θ y.out := by
  have := hC.1.1
  refine (shadowStateSum_discWithAnnuli hC hS hr hr' F hx hy 0).trans ?_
  simp only [Pi.zero_apply, zpow_zero, mul_one]
  exact (finsum_ribbonScalarDim_mul_finrank hC hS _).trans
    (hC.1.2.1.ribbonScalarDim_tensor k IsTensor.unit_end _ _)

end HopfLink

include hS in
/-- **A fundamental shadow link** with one true vertex and the colours `x 0`, `x 1` and `x 2` of its
three components.  The sum is the 6j-symbol of the colours, contracted along the two loops of
singular edges. -/
theorem shadowStateSum_oneVertex (F : (listed OneVertex.triangles).GermFrame)
    {b : ConnectedComponents ((listed OneVertex.triangles).boundary 2).space → SimpleClass C}
    {x : Fin 3 → SimpleClass C} (hx : ∀ i, b (OneVertex.point i) = x i) {κ κ' : Type*} [Fintype κ]
    [Fintype κ']
    (f : Module.Basis κ k
      (multiplicitySpace SimpleClass.out (x 0, true) (x 2, false) (x 2, true)))
    (f' : Module.Basis κ' k
      (multiplicitySpace SimpleClass.out (x 2, false) (x 1, true) (x 2, true))) :
    shadowStateSum hC r OneVertex.isOrientationTable.orientation F (fun _ => 0) b =
      ∑ i, ∑ j, normalisedSixJ k θ SimpleClass.out (f i) (f' j) (dualGermVector k θ _ f i)
        (dualGermVector k θ _ f' j) := by
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have := hC.2.1
  have h := twist_eq_and_root_ne_zero hS hr
  rw [shadowStateSum, OneVertex.linkStates_eq, funext hx, finsum_mem_singleton, contraction_eq]
  simp only [OneVertex.regionEuler_eq_zero, zpow_zero, mul_one, finprod_one, one_mul]
  exact OneVertex.vertexEdgeFactor_eq_sum_bases hC.1.2 (fun a => (h a).1) (fun a => (h a).2)
    (fun t ht => OneVertex.isRegionTable.faceColour_eq x _ ht) F f f'

section LinkChoices

variable {n : ℕ} {κ : Type*} {Δ : Finset (Finset (Fin n))} {c : Finset (Fin n) → κ}
  {L : κ → List (Finset (Fin n))} (hT : IsRegionTable Δ c L)
  (hval : ∀ w x, (listed Δ).IsSingularEdge w x →
    ((listed Δ).branches w).ncard = 2 ∨ ((listed Δ).branches w).ncard = 4)
  {ε ε' : (listed Δ).RegionOrientation} (F F' : (listed Δ).GermFrame)
  (g : Regions (listed Δ).space → ℤ)
  (b : ConnectedComponents ((listed Δ).boundary 2).space → SimpleClass C)

include hS hT hval

/-- **The frame does not matter** for a polyhedron that ends at a link, if its singular edges do not
end there. -/
theorem shadowStateSum_eq_of_frames_of_link :
    shadowStateSum hC r ε F g b = shadowStateSum hC r ε F' g b := by
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  refine finsum_mem_congr rfl fun φ _ => congrArg _ ?_
  obtain ⟨ψ, rfl⟩ : ∃ ψ : κ → SimpleClass C, ψ ∘ hT.regionsEquiv = φ :=
    ⟨φ ∘ hT.regionsEquiv.symm, by ext; simp⟩
  rw [contraction_eq, contraction_eq]
  exact ShadowFrames.vertexEdgeFactor_eq_of_frames hC.1.2 (fun a => (h a).1) (fun a => (h a).2)
    (finite_faces_listed _) hval
    (fun _ _ _ => hT.eq_of_sameCorner fun t ht => hT.faceColour_eq ψ _ ht) F' F

/-- **A link that runs the other way** has the dual colours: the components run as the boundary of
the regions, and all regions are turned round. -/
theorem shadowStateSum_turned (hε : ∀ v, ε'.toFun v = -ε.toFun v) :
    haveI := hC.1.1
    shadowStateSum hC r ε' F' g (fun K => SimpleClass.dual k (b K)) =
      shadowStateSum hC r ε F g b := by
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  rw [← shadowStateSum_eq_of_frames_of_link hC hS hr hr' hT hval F F']
  have hd := SimpleClass.dual_involutive k (C := C)
  have hb : Set.BijOn (fun φ Y => SimpleClass.dual k (φ Y)) (linkStates (listed Δ) b)
      (linkStates (listed Δ) fun K => SimpleClass.dual k (b K)) :=
    ⟨fun φ hφ x Y hx => congrArg _ (hφ x Y hx), hd.injective.comp_left.injOn, fun φ hφ =>
      ⟨fun Y => SimpleClass.dual k (φ Y), fun x Y hx => (congrArg _ (hφ x Y hx)).trans (hd _),
        funext fun Y => hd _⟩⟩
  refine (finsum_mem_eq_of_bijOn _ hb fun φ _ => ?_).symm
  obtain ⟨ψ, rfl⟩ : ∃ ψ : κ → SimpleClass C, ψ ∘ hT.regionsEquiv = φ :=
    ⟨φ ∘ hT.regionsEquiv.symm, by ext; simp⟩
  congr 1
  · exact finprod_congr fun Y => by rw [hC.1.2.ribbonScalarDim_dual_out k, hr']
  have hcol := fun t ht => hT.faceColour_eq ψ (SimpleClass.unit k C) (t := t) ht
  have hcol' : ∀ t ∈ Δ, faceColour (fun Y => SimpleClass.dual k ((ψ ∘ hT.regionsEquiv) Y))
      (SimpleClass.unit k C) (t.image corner) = SimpleClass.dual k (ψ (c t)) := fun t ht =>
    hT.faceColour_eq (fun i => SimpleClass.dual k (ψ i)) _ ht
  rw [contraction_eq, contraction_eq]
  refine (ShadowFrames.vertexEdgeFactor_eq_of_iso hC.1.2.1 (finite_faces_listed _) hval
    (fun _ _ _ => hT.eq_of_sameCorner hcol) (fun _ _ _ => hT.eq_of_sameCorner
      (φ := fun i => SimpleClass.dual k (ψ i)) hcol') fun w x y hf => ?_).symm
  obtain ⟨h1, h2, h3, hf'⟩ := ShadowFrames.isOrderedFace_triple.1 hf
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Δ, t.image corner = {w, x, y} := by
    obtain ⟨u, ⟨-, t, ht, hut⟩, e⟩ := mem_faces_realise_iff.1 hf'
    refine ⟨t, ht, ?_⟩
    rw [← Finset.eq_of_subset_of_card_le hut, e]
    rw [hT.card_eq t ht, ← Finset.card_image_of_injective u corner_injective, e,
      Finset.card_eq_three.2 ⟨w, x, y, h1, h2, h3, rfl⟩]
  rw [← e, hcol t ht, hcol' t ht, hr', hε]
  refine ⟨rfl, ?_⟩
  have : decide (-ε.toFun ![w, x, y] = ε.toFun ![w, x, y]) = false := by
    rcases ε.toFun_eq_one_or _ hf with e | e <;> simp [e]
  rw [this]
  exact (SimpleClass.nonempty_dual_out_iso k (ψ (c t)) ((ψ (c t)).outᘁ : C)).map Iso.symm

end LinkChoices

end Links

/-! ### Links coloured by half-integers -/

section HalfIntegers

open QuantumGroup QuantumSl2 QuantumSl2.FundamentalQuotient StatementNotions.ShadowLinks

variable {k : Type} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- The colour `n / 2` of a component of a link in the theory of quantum `sl₂`: the class of the
simple module of dimension `n + 1`. -/
noncomputable def spinColour (n : ℕ) (hn : n + 1 < ℓ) : SimpleClass (FundamentalQuotient s) :=
  haveI := simple_weyl hℓ hs hn (isFundamentalSummand_weylModule_of_lt hℓ hs (by omega))
  SimpleClass.mk (weyl s n (isFundamentalSummand_weylModule_of_lt hℓ hs (by omega)))

variable (hq : (s : k) ^ (2 * ℓ) ≠ 1) {r : SimpleClass (FundamentalQuotient s) → k}
  (hr : ∀ a, r a ^ 2 = twistScalar k (twist s) a.out)
  (hr' : haveI := (isModular_twist hℓ hs hq).1.1; ∀ a, r (SimpleClass.dual k a) = r a)

/-- **The unknot** with the half-integer colour `n / 2` has the sum `[n + 1]`, the value of its
coloured Jones polynomial at the root of unity `s`. -/
theorem shadowStateSum_unknot_spin (ε : (listed (n := 4) {{0, 1, 2}}).RegionOrientation)
    (F : (listed (n := 4) {{0, 1, 2}}).GermFrame) {n : ℕ} (hn : n + 1 < ℓ) :
    shadowStateSum (isModular_twist hℓ hs hq) r ε F (fun _ => 0) (fun _ => spinColour hℓ hs n hn) =
      qInt (s ^ 2) ((n : ℤ) + 1) := by
  have := simple_weyl hℓ hs hn (isFundamentalSummand_weylModule_of_lt hℓ hs (by omega))
  rw [shadowStateSum_unknot _ hr hr', zpow_zero, mul_one, ← ribbonScalarDim_twist_weyl hℓ hs
    (isFundamentalSummand_weylModule_of_lt hℓ hs (show n < ℓ by omega))]
  exact ribbonScalarDim_eq_of_iso k _ (SimpleClass.nonempty_out_mk_iso _).some

/-- **The Hopf link** with the half-integer colours `(n + 1) / 2` and `1 / 2` of its components has
the sum `[2 (n + 2)]`. -/
theorem shadowStateSum_hopfLink_spin [IsAlgClosed k] (F : (listed HopfLink.triangles).GermFrame)
    {b : ConnectedComponents ((listed HopfLink.triangles).boundary 2).space →
      SimpleClass (FundamentalQuotient s)} {n : ℕ} (hn : n + 2 < ℓ)
    (hx : b (HopfLink.point 0) = spinColour hℓ hs (n + 1) (by omega))
    (hy : b (HopfLink.point 1) = spinColour hℓ hs 1 (by omega)) :
    shadowStateSum (isModular_twist hℓ hs hq) r HopfLink.isOrientationTable.orientation F
      (![2, -2, -2] ∘ HopfLink.isRegionTable.regionsEquiv) b = qInt (s ^ 2) (2 * (n : ℤ) + 4) := by
  have hw := fun m (hm : m < ℓ) => isFundamentalSummand_weylModule_of_lt hℓ hs hm
  have h1 := simple_weyl hℓ hs (show n + 1 + 1 < ℓ by omega) (hw _ (by omega))
  have h2 := simple_weyl hℓ hs (show 1 + 1 < ℓ by omega) (hw _ (by omega))
  have h0 : qInt (s ^ 2) ((n : ℤ) + 2) ≠ 0 := fun h => by
    have h3 := qInt_sq_eq_zero_iff_dvd hℓ hs (n + 2)
    push_cast at h3
    have := Nat.le_of_dvd (by omega) (h3.mp h)
    omega
  rw [shadowStateSum_hopfLink (isModular_twist hℓ hs hq) (fun X _ =>
    FundamentalQuotient.bijective_algebraMap_end_of_simple hℓ hs X) hr hr' F hx hy]
  obtain ⟨e⟩ := nonempty_weyl_one_iso (hw 1 (by omega))
  refine (sMatrix_mk_mk k _ _ _).trans ?_
  rw [sPairing_congr (twist s) (Iso.refl _) e,
    sPairing_twist_weyl_fundamental n (hw _ (by omega)) _ (hw _ (by omega)) h0]
  exact endScalar_smul_id k
    (id_ne_zero_of_injective_algebraMap (k := k) (bijective_algebraMap_end_unit hℓ hs).1) _

end HalfIntegers

/-! ### Colours with given contractions -/

section Models

open TensorCat.Pointed TensorCat.Pointed.ShadowModels TriangleModel ShadowModels PointedShadow
  Geometry.SimplicialComplex.StateSumSanity

/-- The suspended tetrahedral graph has two true vertices, and four of its six regions meet in a
cycle.  With fermions on the cycle it contracts to `-1`. -/
theorem contraction_suspension (hθ : IsRibbon (autOfUnits (b := flatFive) signTwistFive)) :
    contraction (ZMod 5) hθ fermionsFive (fun i => if i = 0 then 1 else 2) suspensionOrientation
      suspensionFrame cycleColour = -1 :=
  (contraction_eq _ _ _ _ _ _ _).trans vertexEdgeFactor_suspension

/-- Three discs on a circle with anyons of the charges `0`, `1` and `2` in `ℤ/3`, which add up to
`0`, contract to `1`. -/
theorem contraction_coneColour
    (hθ : IsRibbon (autOfUnits (b := bicharThree) bicharThree.quadratic)) :
    contraction (ZMod 7) hθ anyons (fun i => if i = 0 then 1 else 4)
      coneOrientation coneFrame coneColour = 1 :=
  (contraction_eq _ _ _ _ _ _ _).trans vertexEdgeFactor_cones

/-- Three discs on a circle with anyons of charges in `ℤ/3`: however the discs are oriented, the
contraction is the dimension of the multiplicity space of the circle, `1` if the signed charges add
up to `0` and `0` otherwise. -/
theorem contraction_cones (hθ : IsRibbon (autOfUnits (b := bicharThree) bicharThree.quadratic))
    (f : Fin 3 → Bool) (a : Fin 3 → ZMod 3) :
    contraction (ZMod 7) hθ anyons (fun i => if i = 0 then 1 else 4) (turnedOrientation f)
      coneFrame (a ∘ coneRegion) = if turnedSum f a = 0 then 1 else 0 := by
  rw [contraction_eq]
  split_ifs with h
  exacts [vertexEdgeFactor_cones_turned f a h, vertexEdgeFactor_cones_turned_zero f a h]

end Models

end FurtherTheory.ShadowSanity

/-! ### Admissible states and half-integers -/

namespace Supplements.ShadowSanity

open CategoryTheory hiding ConnectedComponents SimpleClass
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowSanity QuantumGroup QuantumSl2 QuantumSl2.FundamentalQuotient

universe w v u

/-- **Only admissible states count**: a colouring contracts to `0` if its three colours along some
singular edge have no invariant vector. -/
theorem contraction_of_not_admissible {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k]
    [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : ι → C) (r : ι → k)
    (ε : T.RegionOrientation) (F : T.GermFrame) (col : Finset E → ι) (e : FirstEnds F)
    (he : Subsingleton (germSpace V ε F col e.1.1 e.1.2)) : contraction k hθ V r ε F col = 0 := by
  have : IsEmpty (Module.Free.ChooseBasisIndex k (germSpace V ε F col e.1.1 e.1.2)) :=
    ⟨fun i => (Module.Free.chooseBasis k _).ne_zero i (Subsingleton.elim _ _)⟩
  have : IsEmpty (EdgeStates k V ε F col) := ⟨fun s => this.false (s e)⟩
  exact finsum_of_isEmpty _

section Multiplicities

open Supplements.ShadowStateSum TensorCat.Pointed TensorCat.Pointed.ShadowModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : SimpleClass C → k}

open Classical in
/-- The contribution of a colouring `φ` without multiplicities: the factors of the regions times the
normalised 6j-symbols of the six colours at each true vertex, and `0` if some edge is not
admissible. -/
noncomputable def symmetricTerm (hC : IsModular k θ) (r : SimpleClass C → k)
    (f : ∀ x y z : SimpleClass C × Bool, multiplicitySpace SimpleClass.out x y z)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → SimpleClass C) : k :=
  haveI := hC.1.1
  let col := faceColour φ (SimpleClass.unit k C)
  if IsAdmissible SimpleClass.out ε F col then
    (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
      ∏ᶠ w : {w : E // (T.branches w).ncard = 4}, cornerSixJ k θ ε F col f w
  else 0

/-- **Without multiplicities** the state sum of a closed polyhedron runs over the admissible
colourings.  The contraction of each is the product over the true vertices of the normalised
6j-symbols of the six colours there, for a symmetric system `f` of vectors. -/
theorem shadowStateSum_of_isSymmetricSystem (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (hC : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
    (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)
    {f : ∀ x y z : SimpleClass C × Bool, multiplicitySpace SimpleClass.out x y z}
    (hf : IsSymmetricSystem θ r f) (ε : T.RegionOrientation) (F : T.GermFrame)
    (g : Regions T.space → ℤ) :
    shadowStateSum hC r ε F g = ∑ᶠ φ, symmetricTerm hC r f ε F g φ :=
  shadowStateSum_eq_finsum hT hX hC hS hr hr' hf ε F g

/-- The anyons with charges in `ℤ/3` have a symmetric system of vectors. -/
theorem exists_isSymmetricSystem_anyons : ∃ f,
    IsSymmetricSystem (autOfUnits (b := bicharThree) bicharThree.quadratic) (V := anyons)
      (fun i => if i = 0 then (1 : ZMod 7) else 4) f := by
  let d : ZMod 3 × Bool → ZMod 3 := fun x => if x.2 then x.1 else -x.1
  have hd : ∀ x, (legObj anyons x).deg = d x := by rintro ⟨i, _ | _⟩ <;> rfl
  have hdim : ∀ x y z, Module.finrank (ZMod 7) (multiplicitySpace anyons x y z) =
      if 0 = d x + (d y + d z) then 1 else 0 := fun x y z => by
    rw [← hd, ← hd, ← hd]
    exact finrank_hom ..
  have hcap : ∀ x, capFactor anyons bicharThree.quadratic x = 1 := by
    simp only [capFactor, anyons]
    decide +kernel
  have hex : ∀ x y z, ∃ f : multiplicitySpace anyons x y z,
      scalar f = if 0 = d x + (d y + d z) then 1 else 0 := fun x y z => by
    split_ifs with h
    · exact ⟨ofScalar 1 (by rwa [← hd, ← hd, ← hd] at h), rfl⟩
    · exact ⟨0, rfl⟩
  choose f hf using hex
  refine ⟨f, fun x y z => ?_, fun x y z => hom_ext ?_, fun x y z => hom_ext ?_, fun x y z h => ?_⟩
  · rw [hdim]
    split_ifs <;> simp
  · rw [scalar_swapFirst, hf, hf, hd, hd]
    revert x y z
    decide +kernel
  · rw [scalar_swapLast, hf, hf, hd, hd]
    revert x y z
    decide +kernel
  · rw [hdim] at h
    rw [multiplicityPairing_eq, hcap, hcap, hcap, hf, hf]
    revert x y z
    decide +kernel

end Multiplicities

section OneVertex

open StatementNotions.ShadowCircles StatementNotions.ShadowLinks

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

open Classical in
/-- The 6j-symbol of the colours at the true vertex of a polyhedron with one vertex and two loops of
singular edges, contracted along the loops. -/
noncomputable def loopSymbol (hC : IsModular k θ) (x : Fin 3 → SimpleClass C) : k :=
  haveI := hC.1.1
  let f := Module.Free.chooseBasis k
    (multiplicitySpace SimpleClass.out (x 0, true) (x 2, false) (x 2, true))
  let f' := Module.Free.chooseBasis k
    (multiplicitySpace SimpleClass.out (x 2, false) (x 1, true) (x 2, true))
  ∑ᶠ (i) (j), normalisedSixJ k θ SimpleClass.out (f i) (f' j) (dualGermVector k θ _ f i)
    (dualGermVector k θ _ f' j)

/-- **One true vertex.**  The sum of a shadow link whose shadow has one true vertex is the 6j-symbol
of the colours `b` of its three components. -/
theorem shadowStateSum_eq_loopSymbol (hC : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) {r : SimpleClass C → k}
    (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
    (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a)
    (F : (listed OneVertex.triangles).GermFrame)
    (b : ConnectedComponents ((listed OneVertex.triangles).boundary 2).space → SimpleClass C) :
    shadowStateSum hC r OneVertex.isOrientationTable.orientation F (fun _ => 0) b =
      loopSymbol hC fun i => b (OneVertex.point i) := by
  have := hC.1.1
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  refine (shadowStateSum_oneVertex hC hS hr hr' F (fun _ => rfl) (Module.Free.chooseBasis k _)
    (Module.Free.chooseBasis k _)).trans ?_
  simp only [loopSymbol, finsum_eq_sum_of_fintype]

end OneVertex

variable {k : Type} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- The half-integer `n / 2` as a colour of the theory of order `ℓ`. -/
noncomputable def spin (n : Fin (ℓ - 1)) : SimpleClass (FundamentalQuotient s) :=
  spinColour hℓ hs n (Nat.add_lt_of_lt_sub n.2)

/-- The colours of the theory of order `ℓ` are the half-integers from `0` to `(ℓ - 2) / 2`. -/
theorem bijective_spin : Function.Bijective (spin hℓ hs) := by
  have hw := fun n (hn : n < ℓ) => isFundamentalSummand_weylModule_of_lt hℓ hs hn
  refine ⟨fun m n h => Fin.ext ?_, fun a => ?_⟩
  · have := simple_weyl hℓ hs (show (m : ℕ) + 1 < ℓ by omega) (hw m (by omega))
    have := simple_weyl hℓ hs (show (n : ℕ) + 1 < ℓ by omega) (hw n (by omega))
    refine eq_of_nonempty_weylSeq_iso hℓ hs m n (by omega) (by omega) ?_
    rw [weylSeq_eq hℓ hs (by omega) (hw m (by omega)),
      weylSeq_eq hℓ hs (by omega) (hw n (by omega))]
    exact (SimpleClass.mk_eq_mk_iff _ _).1 h
  · obtain ⟨n, hn, e⟩ := exists_weylSeq_iso_of_simple hℓ hs a.out inferInstance
    have := simple_weyl hℓ hs hn (hw n (by omega))
    rw [weylSeq_eq hℓ hs (by omega) (hw n (by omega))] at e
    exact ⟨⟨n, by omega⟩, ((SimpleClass.mk_eq_mk_iff _ _).2 (e.map Iso.symm)).trans
      (SimpleClass.mk_out a)⟩

/-- The simple module of dimension `n + 1` represents the colour `n / 2`. -/
theorem nonempty_spin_out_iso (n : Fin (ℓ - 1)) : Nonempty ((spin hℓ hs n).out ≅
    weyl s n (isFundamentalSummand_weylModule_of_lt hℓ hs (by omega))) :=
  haveI := simple_weyl hℓ hs (show (n : ℕ) + 1 < ℓ by omega)
    (isFundamentalSummand_weylModule_of_lt hℓ hs (by omega))
  SimpleClass.nonempty_out_mk_iso _

/-- The colour `n / 2` has the dimension `[n + 1]` and the twist `s ^ (n (n + 2))`. -/
theorem dim_and_twist_spin (n : Fin (ℓ - 1)) :
    ribbonScalarDim k (twist s) (spin hℓ hs n).out = qInt (s ^ 2) ((n : ℤ) + 1) ∧
      twistScalar k (twist s) (spin hℓ hs n).out = (s : k) ^ ((n : ℕ) * (n + 2)) := by
  have hw := isFundamentalSummand_weylModule_of_lt hℓ hs (show (n : ℕ) < ℓ by omega)
  obtain ⟨e⟩ := nonempty_spin_out_iso hℓ hs n
  exact ⟨(ribbonScalarDim_eq_of_iso k _ e).trans (ribbonScalarDim_twist_weyl hℓ hs hw),
    (twistScalar_eq_of_iso k _ e).trans (twistScalar_twist_weyl hℓ hs (by omega) hw)⟩

/-- **The theory of order `ℓ`.**  The states of a shadow of a link with half-integer colours are the
colourings of the regions by half-integers that extend them, and the state sum adds up their
weights. -/
theorem shadowStateSum_spin (hq : (s : k) ^ (2 * ℓ) ≠ 1)
    {r : SimpleClass (FundamentalQuotient s) → k}
    (hr : ∀ a, r a ^ 2 = twistScalar k (twist s) a.out)
    (hr' : haveI := (isModular_twist hℓ hs hq).1.1; ∀ a, r (SimpleClass.dual k a) = r a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (b : ConnectedComponents (T.boundary 2).space → Fin (ℓ - 1)) :
    haveI := (isModular_twist hℓ hs hq).1.1
    shadowStateSum (isModular_twist hℓ hs hq) r ε F g (spin hℓ hs ∘ b) =
      ∑ᶠ φ ∈ linkStates T b,
        (∏ᶠ Y, qInt (s ^ 2) ((φ Y : ℤ) + 1) ^ regionEuler T Y.1 * r (spin hℓ hs (φ Y)) ^ g Y) *
          contraction k (isModular_twist hℓ hs hq).1.2 SimpleClass.out r ε F
            (faceColour (spin hℓ hs ∘ φ) (SimpleClass.unit k _)) := by
  have hbij := bijective_spin hℓ hs
  have hstates : Set.BijOn (fun φ => spin hℓ hs ∘ φ) (linkStates T b)
      (linkStates T (spin hℓ hs ∘ b)) := by
    refine ⟨fun φ hφ x Y h => congrArg _ (hφ x Y h), hbij.injective.comp_left.injOn,
      fun ψ hψ => ?_⟩
    choose φ hφ using fun Y => hbij.surjective (ψ Y)
    exact ⟨φ, fun x Y h => hbij.injective ((hφ Y).trans (hψ x Y h)), funext hφ⟩
  refine (finsum_mem_eq_of_bijOn _ hstates fun φ _ => ?_).symm
  simp only [Function.comp_apply, (dim_and_twist_spin hℓ hs _).1]

end Supplements.ShadowSanity
