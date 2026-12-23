/-
Subordinate triangulations carried along homeomorphisms.
-/
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.Hyperbolic.SimplexSign
import Canon.ThreeDIndex.Invariance.Proofs.Rigidity
import Canon.ThreeDIndex.Invariance.Proofs.Subordination
import Canon.ThreeDIndex.Invariance.Proofs.Layering.Moebius
import Canon.ThreeDIndex.Invariance.Proofs.Transport.Cells
import Canon.ThreeDIndex.Subordinate

/-!
# Subordinate triangulations carried along a homeomorphism

An orientation-preserving homeomorphism of two manifolds with hyperbolic interiors of finite
volume is, on hyperbolic space, asymptotic at the parabolic fixed points to a Möbius
transformation.  So it carries a triangulation subordinate to the Epstein–Penner decomposition of
the first to one subordinate to that of the second.

## Main definitions

* `SpineCalculus.carryLift`: the lifts of the carried triangulation.

## Main results

* `SpineCalculus.isSubordinate_mapHomeo`: the carried triangulation is subordinate.
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold MatrixGroups OnePoint Topology

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {S' : CompleteStructure ↥((𝓡∂ 3).interior M')}
  {T : GluedTetrahedra M}

/-- The lifts of a carried triangulation are those of the triangulation followed by a lift of the
homeomorphism. -/
def carryLift (T : GluedTetrahedra M) (f : M ≃ₜ M') (F : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hF : ∀ x, (S'.proj (F x) : M') = f (S.proj x)) : T.Lift S ≃ (T.mapHomeo f).Lift S' where
  toFun L := ⟨L.tet, (F : C(UpperHalfSpace, UpperHalfSpace)).comp L.map,
    fun x => (hF _).trans (congrArg f (L.proj_map x))⟩
  invFun L := ⟨L.tet, (F.symm : C(UpperHalfSpace, UpperHalfSpace)).comp L.map, fun x =>
    f.injective ((hF _).symm.trans
      (((congrArg (fun y => (S'.proj y : M')) (F.apply_symm_apply _))).trans (L.proj_map x)))⟩
  left_inv L := by
    obtain ⟨t, m, h⟩ := L
    simp only [Lift.mk.injEq, true_and]
    ext x : 1
    exact F.symm_apply_apply _
  right_inv L := by
    obtain ⟨t, m, h⟩ := L
    simp only [Lift.mk.injEq, true_and]
    ext x : 1
    exact F.apply_symm_apply _

variable {f : M ≃ₜ M'} {F : UpperHalfSpace ≃ₜ UpperHalfSpace}
  (hF : ∀ x, (S'.proj (F x) : M') = f (S.proj x))

/-- Carried lifts are glued when the lifts are. -/
theorem isGlued_carryLift_iff (L L' : T.Lift S) (b : Fin 4) :
    (carryLift T f F hF L).IsGlued b (carryLift T f F hF L') ↔ L.IsGlued b L' :=
  ⟨fun h => ⟨h.1, fun x y hx hy => F.injective (h.2 x y hx hy)⟩,
    fun h => ⟨h.1, fun x y hx hy => congrArg F (h.2 x y hx hy)⟩⟩

variable (A : SL(2, ℂ)) (v : T.Lift S → Fin 4 → OnePoint ℂ)

/-- The ideal vertices of the carried lifts. -/
def carryVertices (L : (T.mapHomeo f).Lift S') : Fin 4 → OnePoint ℂ :=
  moebiusAtInfinity A ∘ v ((carryLift T f F hF).symm L)

/-- The ideal vertices of a carried lift are the images of those of the lift. -/
theorem carryVertices_carryLift (L : T.Lift S) :
    carryVertices hF A v (carryLift T f F hF L) = moebiusAtInfinity A ∘ v L := by
  rw [carryVertices, Equiv.symm_apply_apply]

/-- A Möbius transformation is injective at infinity. -/
theorem moebiusAtInfinity_injective : Function.Injective (moebiusAtInfinity A) :=
  Function.LeftInverse.injective (g := moebiusAtInfinity A⁻¹) (moebiusAtInfinity_inv_apply A)

/-- The solid carried lifts in the image of a cell. -/
theorem isSolidIn_carry_iff (P : Set (OnePoint ℂ)) (L : T.Lift S) :
    IsSolidIn (carryVertices hF A v) (moebiusAtInfinity A '' P) (carryLift T f F hF L) ↔
      IsSolidIn v P L := by
  rw [IsSolidIn, IsSolidIn, carryVertices_carryLift, range_comp,
    image_subset_image_iff (moebiusAtInfinity_injective A), isPositiveTetrahedron_moebius_iff]

/-- The sides along the image of a 2-cell. -/
theorem sidesAlong_carry (P P' : Set (OnePoint ℂ)) :
    sidesAlong (carryVertices hF A v) (moebiusAtInfinity A '' P) (moebiusAtInfinity A '' P') =
      Prod.map (carryLift T f F hF) id '' sidesAlong v P P' := by
  ext ⟨L', a⟩
  obtain ⟨L, rfl⟩ := (carryLift T f F hF).surjective L'
  simp only [sidesAlong, mem_ofPred_eq, isSolidIn_carry_iff, carryVertices_carryLift,
    Function.comp_apply, (moebiusAtInfinity_injective A).mem_set_image]
  constructor
  · exact fun h => ⟨(L, a), h, rfl⟩
  · rintro ⟨⟨L₀, a₀⟩, h, e⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain rfl := (carryLift T f F hF).injective e₁
    obtain rfl : a₀ = a := e₂
    exact h

/-- The vertices of a carried side are the images of those of the side. -/
theorem sideVertices_carry (s : T.Lift S × Fin 4) :
    sideVertices (carryVertices hF A v) (Prod.map (carryLift T f F hF) id s) =
      moebiusAtInfinity A '' sideVertices v s := by
  rw [sideVertices, sideVertices, Prod.map_fst, carryVertices_carryLift, image_comp]
  rfl

/-- Glued sides are carried to glued sides. -/
theorem isGluedSide_carry {s s' : T.Lift S × Fin 4} (h : IsGluedSide v s s') :
    IsGluedSide (carryVertices hF A v) (Prod.map (carryLift T f F hF) id s)
      (Prod.map (carryLift T f F hF) id s') :=
  ⟨(isGlued_carryLift_iff hF _ _ _).2 h.1, h.2.1, by
    rw [sideVertices_carry, sideVertices_carry, h.2.2]⟩

/-- A layering is carried to a layering. -/
theorem isLayered_carry {P : Set (OnePoint ℂ)} {X Y : Set (T.Lift S × Fin 4)}
    {l : List (T.Lift S)} (h : IsLayered v P X l Y) :
    IsLayered (carryVertices hF A v) (moebiusAtInfinity A '' P)
      (Prod.map (carryLift T f F hF) id '' X) (l.map (carryLift T f F hF))
      (Prod.map (carryLift T f F hF) id '' Y) := by
  induction h with
  | nil hX hY hglue =>
    refine .nil (isPolygonTriangulation_moebius A (sideVertices_carry hF A v) hX)
      (isPolygonTriangulation_moebius A (sideVertices_carry hF A v) hY) ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨s', hs', hg⟩ := hglue s hs
    exact ⟨_, mem_image_of_mem _ hs', isGluedSide_carry hF A v hg⟩
  | @cons X Y L l s s' a a' hX hs hs' ha hg hg' _ ih =>
    refine .cons (isPolygonTriangulation_moebius A (sideVertices_carry hF A v) hX)
      (mem_image_of_mem _ hs) (mem_image_of_mem _ hs') ha
      (isGluedSide_carry hF A v hg) (isGluedSide_carry hF A v hg') ?_
    have hi : Function.Injective (Prod.map (carryLift T f F hF) (id : Fin 4 → Fin 4)) :=
      (carryLift T f F hF).injective.prodMap Function.injective_id
    rw [image_union, image_sdiff hi, image_pair] at ih
    suffices e : Prod.map (carryLift T f F hF) id '' {x | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'} =
        {x | x.1 = carryLift T f F hF L ∧ x.2 ≠ a ∧ x.2 ≠ a'} by rwa [e] at ih
    ext ⟨L', b⟩
    obtain ⟨L₀, rfl⟩ := (carryLift T f F hF).surjective L'
    constructor
    · rintro ⟨⟨L₁, b₁⟩, ⟨rfl, hb⟩, e⟩
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain rfl : b₁ = b := e₂
      exact ⟨e₁.symm, hb⟩
    · rintro ⟨e, hb⟩
      exact ⟨(L₀, b), ⟨(carryLift T f F hF).injective e, hb⟩, rfl⟩

/-- A bridge is carried to a bridge. -/
theorem isBridge_carry {P P' : Set (OnePoint ℂ)} {l : List (T.Lift S)}
    (h : IsBridge v P P' l) :
    IsBridge (carryVertices hF A v) (moebiusAtInfinity A '' P) (moebiusAtInfinity A '' P')
      (l.map (carryLift T f F hF)) := by
  rw [IsBridge, ← image_inter (moebiusAtInfinity_injective A), sidesAlong_carry, sidesAlong_carry]
  exact isLayered_carry hF A v h

/-- A triangulated cell is carried to a triangulated cell. -/
theorem isTriangulatedCell_carry {P : Set (OnePoint ℂ)} (hP : P.Finite)
    (hspan : affineSpan ℝ (kleinPoint '' P) = ⊤)
    (hspan' : affineSpan ℝ (kleinPoint '' (moebiusAtInfinity A '' P)) = ⊤)
    (h : IsTriangulatedCell v P) :
    IsTriangulatedCell (carryVertices hF A v) (moebiusAtInfinity A '' P) := by
  obtain ⟨hreg, hinj⟩ := h
  let 𝓕 : Set (Set (OnePoint ℂ)) := (fun L => range (v L)) '' {L | IsSolidIn v P L}
  have h1 : {R | ∃ L, IsSolidIn v P L ∧ R = kleinPoint '' range (v L)} =
      (fun G => kleinPoint '' G) '' 𝓕 := by
    ext R
    simp [𝓕, eq_comm]
  rw [h1] at hreg
  refine ⟨?_, fun L hL L' hL' e => ?_⟩
  · convert isRegularTriangulation_moebius A hP hspan hspan'
      (by rintro _ ⟨L, hL, rfl⟩; exact hL.1) hreg using 1
    ext R
    simp only [𝓕, mem_ofPred_eq, image_image]
    constructor
    · rintro ⟨L', hL', rfl⟩
      obtain ⟨L, rfl⟩ := (carryLift T f F hF).surjective L'
      exact ⟨L, (isSolidIn_carry_iff hF A v P L).1 hL', by
        rw [carryVertices_carryLift, range_comp, image_image]⟩
    · rintro ⟨L, hL, rfl⟩
      exact ⟨_, (isSolidIn_carry_iff hF A v P L).2 hL, by
        rw [carryVertices_carryLift, range_comp, image_image]⟩
  · obtain ⟨L₁, rfl⟩ := (carryLift T f F hF).surjective L
    obtain ⟨L₂, rfl⟩ := (carryLift T f F hF).surjective L'
    simp only [carryVertices_carryLift, range_comp] at e
    rw [hinj ((isSolidIn_carry_iff hF A v P L₁).1 hL) ((isSolidIn_carry_iff hF A v P L₂).1 hL')
      ((moebiusAtInfinity_injective A).image_injective e)]

variable {A v}

/-- **Subordinate triangulations are carried to subordinate triangulations** by
orientation-preserving homeomorphisms. -/
theorem isSubordinate_mapHomeo (hS : S.IsOriented) (hS' : S'.IsOriented) (hvol : S.volume < ⊤)
    (hvol' : S'.volume < ⊤) (f : M ≃ₜ M')
    (f₀ : C(↥((𝓡∂ 3).interior M), ↥((𝓡∂ 3).interior M')))
    (hf₀ : ∀ p : ↥((𝓡∂ 3).interior M), (f₀ p : M') = f p) (hp : S.PreservesOrientation S' f₀)
    (hT : T.IsSubordinate S) : (T.mapHomeo f).IsSubordinate S' := by
  have hp' : S.PreservesOrientation S' (interiorHomeomorph f) := by
    rwa [show ⇑(interiorHomeomorph f) = ⇑f₀ from funext fun p =>
      Subtype.ext ((coe_interiorHomeomorph f p).trans (hf₀ p).symm)]
  obtain ⟨A, F, hFproj, hA, -, hlim⟩ :=
    exists_lift_tendsto hS hS' hvol hvol' (interiorHomeomorph f) hp'
  have hF : ∀ x, (S'.proj (F x) : M') = f (S.proj x) := fun x => by
    rw [hFproj, coe_interiorHomeomorph]
  obtain ⟨k, g, v, hg, hv, hcells, hbridge, hall⟩ := exists_isFilled_of_isSubordinate hT
  have hid := hT.1
  have hg' : S'.IsEqualVolumeSystem fun i => A * g i :=
    EpsteinPenner.isEqualVolumeSystem_of_conj hA hg
  have hiff := EpsteinPenner.isCanonicalCell_image_iff_of_conj hA hS hg hg'
  have hback : ∀ P, S'.IsCanonicalCell (fun i => A * g i) P →
      ∃ P₀, S.IsCanonicalCell g P₀ ∧ moebiusAtInfinity A '' P₀ = P := fun P hP => by
    have e : moebiusAtInfinity A '' (moebiusAtInfinity A⁻¹ '' P) = P := by
      simp only [image_image, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one,
        image_id']
    exact ⟨_, (hiff _).1 (e.symm ▸ hP), e⟩
  have hpar : ∀ (L : T.Lift S) a, IsParabolicFixedPoint S.Γ (v L a) := fun L a => by
    rcases hall L with ⟨P, hP, hL⟩ | ⟨P, hP, P', -, -, -, l, hl, hL⟩
    · exact EpsteinPenner.isParabolicFixedPoint_of_mem_canonicalCell hS hP (hL.1 (mem_range_self a))
    · exact EpsteinPenner.isParabolicFixedPoint_of_mem_canonicalCell hS hP
        ((injective_and_range_subset_of_isLayered hl L hL).2 (mem_range_self a)).1
  refine ⟨hid, k, fun i => A * g i, carryVertices hF A v, hg', fun L' a y hy ha => ?_,
    fun P hP => ?_, fun P hP P' hP' hne h3 => ?_, fun L' => ?_⟩
  · obtain ⟨L, rfl⟩ := (carryLift T f F hF).surjective L'
    rw [carryVertices_carryLift]
    exact (hlim _ (hpar L a)).comp (hv L a y hy ha)
  · obtain ⟨P₀, hP₀, rfl⟩ := hback P hP
    exact isTriangulatedCell_carry hF A v (EpsteinPenner.finite_canonicalCell hS hP₀).1
      hP₀.2.choose_spec.2.2 hP.2.choose_spec.2.2 (hcells P₀ hP₀)
  · obtain ⟨P₀, hP₀, rfl⟩ := hback P hP
    obtain ⟨P₁, hP₁, rfl⟩ := hback P' hP'
    rw [← image_inter (moebiusAtInfinity_injective A),
      ncard_image_of_injective _ (moebiusAtInfinity_injective A)] at h3
    obtain ⟨l, hl⟩ := hbridge P₀ hP₀ P₁ hP₁ (fun e => hne (by rw [e])) h3
    exact ⟨_, isBridge_carry hF A v hl⟩
  · obtain ⟨L, rfl⟩ := (carryLift T f F hF).surjective L'
    rcases hall L with ⟨P, hP, hL⟩ | ⟨P, hP, P', hP', hne, h3, l, hl, hL⟩
    · exact .inl ⟨_, (hiff P).2 hP, (isSolidIn_carry_iff hF A v P L).2 hL⟩
    · refine .inr ⟨_, (hiff P).2 hP, _, (hiff P').2 hP',
        (moebiusAtInfinity_injective A).image_injective.ne hne, ?_, _,
        isBridge_carry hF A v hl, List.mem_map_of_mem hL⟩
      rwa [← image_inter (moebiusAtInfinity_injective A),
        ncard_image_of_injective _ (moebiusAtInfinity_injective A)]

end SpineCalculus

end
