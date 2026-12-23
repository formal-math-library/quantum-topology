/-
Tests of the elements attached to the cusps.
-/
import Canon.QuantumTeichmuller.CuspElements
import Canon.Lemmas.Checks.CuspElements
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralScalar
import Canon.Lemmas.QuantumTeichmuller.Shadow.ShearFlip
import Canon.Lemmas.FareySet.PuncturedMonogon
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.Skein.QuantumTorusCentralGenerators
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests of the elements attached to the cusps

On the sphere with three punctures the punctures are the three kinds of cusps, the kinds of `∞`,
`0` and `1` being `0`, `1` and `2`, and the edge of index `i` joins the two punctures of the other
kinds.  After the diagonal exchange in the edge `0` the new edge has both its ends at the puncture
of `∞`, which shows the value `2`.  The elements are the Weyl ordered monomials with these
exponents, the product of the three is the square of `H`, and all are central.

For every order of the inner edges the elements are the ordered products of the generators, with
the power of `κ` that the source puts in front.  Without boundary the elements are central, the
coordinate changes carry them to each other and the product of those of all punctures is `H²` on
every Farey set; on the torus with one puncture `H = κ² X₀ X₁ X₂`; on the pentagon, which has
boundary, neither element is central.
-/

noncomputable section

namespace FareySet

namespace CuspElementsSanity

open IdealTriangulation Modular Polygon Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Property: the number of ends does not depend on the cusp chosen over the puncture. -/
theorem cuspEndCount_orbit (T : IdealTriangulation G p cusp ι) {c d : C}
    (h : d ∈ MulAction.orbit G c) (i : ι) : T.cuspEndCount d i = T.cuspEndCount c i := by
  obtain ⟨g, rfl⟩ := h
  exact T.cuspEndCount_smul g c i

/-- Property: there are at most two ends. -/
theorem cuspEndCount_le_two (T : IdealTriangulation G p cusp ι) (c : C) (i : ι) :
    T.cuspEndCount c i ≤ 2 := by
  classical
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b =>
    rw [T.cuspEndCount_eq c hs]
    split_ifs <;> omega

/-- Property: an edge that runs into a cusp has an end at its puncture, and two when its other
end is a translate of the same cusp. -/
theorem cuspEndCount_of_label (T : IdealTriangulation G p cusp ι) {a b : C} {i : ι}
    (h : T.label s(a, b) = some i) :
    1 ≤ T.cuspEndCount a i ∧ (b ∈ MulAction.orbit G a → T.cuspEndCount a i = 2) ∧
      (b ∉ MulAction.orbit G a → T.cuspEndCount a i = 1) := by
  classical
  rw [T.cuspEndCount_eq a h, if_pos (MulAction.mem_orbit_self a)]
  exact ⟨by omega, fun hb => by rw [if_pos hb], fun hb => by rw [if_neg hb]⟩

/-- Property: re-indexing carries the numbers of ends along. -/
theorem cuspEndCount_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (c : C)
    (i : ι) : (T.reindex α).cuspEndCount c i = T.cuspEndCount c (α i) := by
  classical
  obtain ⟨s, hs⟩ := T.exists_label_eq (α i)
  induction s using Sym2.ind with
  | _ a b =>
    have hs' : (T.reindex α).label s(a, b) = some i := by
      show (T.label s(a, b)).map α.symm = some i
      rw [hs, Option.map_some, Equiv.symm_apply_apply]
    rw [T.cuspEndCount_eq c hs, (T.reindex α).cuspEndCount_eq c hs']

/-- Every edge of the sphere with three punctures is an inner edge. -/
theorem sphere_isInnerEdge (i : Fin 3) : thricePuncturedSphere.IsInnerEdge i :=
  fun a b h => exists_sbtw_of_ne (fun hab => by
    subst hab
    have := thricePuncturedSphere.label_eq_none_of_isDiag s(a, a) (by simp)
    simp_all)

/-- Value: on the sphere with three punctures the edge `i` has one end at each puncture but that
of kind `i`. -/
theorem cuspEndCount_sphere (c : Cusp) (i : Fin 3) :
    thricePuncturedSphere.cuspEndCount c i = if kind (vec c) = i then 0 else 1 := by
  classical
  obtain ⟨a, b, h⟩ := sphereLabel_surj i
  rw [thricePuncturedSphere.cuspEndCount_eq c (a := a) (b := b)
    (by rw [thricePuncturedSphere_label, h])]
  rw [sphereLabel_eq_some] at h
  have key : ∀ u v w j : Fin 3, u ≠ v → -(u + v) = j →
      ((if w = u then 1 else 0) + if w = v then 1 else 0 : ℕ) = if w = j then 0 else 1 := by
    decide
  have hmem : ∀ x, x ∈ MulAction.orbit sanov c ↔ kind (vec c) = kind (vec x) := fun x => by
    rw [MulAction.mem_orbit_iff, exists_smul_eq_iff]
  simp only [hmem]
  exact key _ _ _ _ (kind_ne_of_abs_det_eq_one h.1) h.2

/-- Value: after the diagonal exchange in the edge `0` of the sphere with three punctures, the new
edge has its two ends at the puncture of `∞` and none at that of `0`. -/
theorem cuspEndCount_flipped :
    ∃ T' : ModelTriangulation sanov Cusp (Fin 3), thricePuncturedSphere.IsFlip T' 0 ∧
      T'.cuspEndCount infty 0 = 2 ∧ T'.cuspEndCount (ofRat 0) 0 = 0 := by
  classical
  obtain ⟨T', hf, hl⟩ := exists_isFlip_thricePuncturedSphere
  refine ⟨T', hf, ?_, ?_⟩
  · rw [T'.cuspEndCount_eq _ hl, if_pos (MulAction.mem_orbit_self _), if_pos]
    rw [MulAction.mem_orbit_iff, exists_smul_eq_iff, vec_infty, vec_half]
    decide
  · rw [T'.cuspEndCount_eq _ hl, if_neg, if_neg] <;>
      rw [MulAction.mem_orbit_iff, exists_smul_eq_iff, vec_ofRat]
    · rw [vec_half]
      decide
    · rw [vec_infty]
      decide

section Elements

variable {R : Type*} [CommRing R]

/-- The edge form on the inner edges of the sphere with three punctures is zero. -/
theorem sphere_edgeFormInner (a b : {i : Fin 3 // thricePuncturedSphere.IsInnerEdge i} → ℤ) :
    thricePuncturedSphere.edgeFormInner a b = 0 := by
  change thricePuncturedSphere.edgeForm _ _ = 0
  simp [edgeForm, adjacency_thricePuncturedSphere]

/-- Value: the three elements of the sphere with three punctures are the monomials with exponents
`(0, 1, 1)`, `(1, 0, 1)` and `(1, 1, 0)`, and `H` is that with `(1, 1, 1)`. -/
theorem cuspElement_sphere (κ : Rˣ) :
    thricePuncturedSphere.cuspElement κ infty = e κ _ (fun i => if i.1 = 0 then 0 else 1) ∧
      thricePuncturedSphere.cuspElement κ (ofRat 0) = e κ _ (fun i => if i.1 = 1 then 0 else 1) ∧
      thricePuncturedSphere.cuspElement κ (ofRat 1) = e κ _ (fun i => if i.1 = 2 then 0 else 1) ∧
      thricePuncturedSphere.surfaceElement κ = e κ _ (fun _ => 1) := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
    refine congrArg (e κ _) (funext fun i => ?_) <;>
    rw [cuspEndCount_sphere] <;>
    obtain ⟨i, hi⟩ := i <;>
    fin_cases i <;>
    simp [vec_infty, vec_ofRat, kind]

/-- Property: on the sphere with three punctures the elements are central, and the product of
those of the three punctures is the square of `H`. -/
theorem cuspElement_sphere_prod (κ : Rˣ) :
    (∀ (c : Cusp) (X : thricePuncturedSphere.InnerChekhovFock R κ),
      Commute (thricePuncturedSphere.cuspElement κ c) X ∧
        Commute (thricePuncturedSphere.surfaceElement κ) X) ∧
    thricePuncturedSphere.cuspElement κ infty *
        thricePuncturedSphere.cuspElement (R := R) κ (ofRat 0) *
        thricePuncturedSphere.cuspElement κ (ofRat 1) =
      thricePuncturedSphere.surfaceElement κ * thricePuncturedSphere.surfaceElement κ := by
  have hmul : ∀ a b, e κ thricePuncturedSphere.edgeFormInner a *
      e κ thricePuncturedSphere.edgeFormInner b = e κ _ (a + b) := fun a b => by
    rw [e_mul_e, sphere_edgeFormInner, zpow_zero, Units.val_one, one_smul]
  have hc : ∀ a X, Commute (e κ thricePuncturedSphere.edgeFormInner a) X := fun a X => by
    induction span_e.ge (Submodule.mem_top (R := R) (x := X)) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      show _ = _
      rw [hmul, hmul, add_comm]
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul r x _ hx => exact hx.smul_right r
  refine ⟨fun c X => ⟨hc _ X, hc _ X⟩, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := cuspElement_sphere (R := R) κ
  rw [h0, h1, h2, h3, hmul, hmul, hmul]
  refine congrArg (e κ _) (funext fun ⟨i, hi⟩ => ?_)
  fin_cases i <;> simp

/-- Property: the elements of one puncture named by two of its cusps agree, so do the elements in
the fraction algebra, which are the images of those of the algebra. -/
theorem cuspFraction_spec [Fintype ι] [IsDomain R] (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (g : G) (c : C) :
    T.cuspElement κ (g • c) = T.cuspElement κ c ∧
      T.cuspFraction κ (g • c) = T.cuspFraction κ c ∧
      T.cuspFraction κ c = toFractionField κ T.edgeFormInner (T.cuspElement κ c) ∧
      T.surfaceFraction κ = toFractionField κ T.edgeFormInner (T.surfaceElement κ) := by
  have h : T.cuspElement κ (g • c) = T.cuspElement κ c :=
    congrArg (e κ _) (funext fun i => by rw [T.cuspEndCount_smul])
  exact ⟨h, congrArg (toFractionField κ T.edgeFormInner) h, rfl, rfl⟩

/-- Value: in the fraction algebra of the sphere with three punctures the product of the three
elements is the square of that of the surface. -/
theorem cuspFraction_sphere [IsDomain R] (κ : Rˣ) :
    thricePuncturedSphere.cuspFraction κ infty *
        thricePuncturedSphere.cuspFraction (R := R) κ (ofRat 0) *
        thricePuncturedSphere.cuspFraction κ (ofRat 1) =
      thricePuncturedSphere.surfaceFraction κ * thricePuncturedSphere.surfaceFraction κ := by
  have h := congrArg (toFractionField κ thricePuncturedSphere.edgeFormInner)
    (cuspElement_sphere_prod (R := R) κ).2
  rw [map_mul, map_mul, map_mul] at h
  exact h

end Elements

/-- Property.  An edge has an end at a puncture exactly when one of its lifts ends at the cusp
that names the puncture. -/
theorem cuspEndCount_pos_iff (T : IdealTriangulation G p cusp ι) (c : C) (i : ι) :
    0 < T.cuspEndCount c i ↔ ∃ b : C, T.label s(c, b) = some i := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      rw [T.cuspEndCount_eq c hs] at h
      by_cases ha : a ∈ MulAction.orbit G c
      · obtain ⟨g, rfl⟩ := ha
        refine ⟨g⁻¹ • b, ?_⟩
        rw [← T.label_smul g, Sym2.map_mk, smul_inv_smul]
        exact hs
      · by_cases hb : b ∈ MulAction.orbit G c
        · obtain ⟨g, rfl⟩ := hb
          refine ⟨g⁻¹ • a, ?_⟩
          rw [← T.label_smul g, Sym2.map_mk, smul_inv_smul, Sym2.eq_swap]
          exact hs
        · simp [ha, hb] at h
  · rintro ⟨b, hb⟩
    rw [T.cuspEndCount_eq c hb, if_pos (MulAction.mem_orbit_self c)]
    omega

/-- Property.  Over cusps taken one over each puncture an edge has two ends in all. -/
theorem sum_cuspEndCount (T : IdealTriangulation G p cusp ι) (s : Finset C)
    (hs : ∀ x : C, ∃! c : C, c ∈ s ∧ x ∈ MulAction.orbit G c) (i : ι) :
    ∑ c ∈ s, T.cuspEndCount c i = 2 := by
  classical
  obtain ⟨l, hl⟩ := T.exists_label_eq i
  induction l using Sym2.ind with
  | _ a b =>
    have h1 : ∀ x : C, (∑ c ∈ s, if x ∈ MulAction.orbit G c then 1 else 0 : ℕ) = 1 := fun x => by
      obtain ⟨c, ⟨hc, hx⟩, hu⟩ := hs x
      rw [Finset.sum_eq_single c (fun d hd hne => if_neg fun h => hne (hu d ⟨hd, h⟩))
        (fun h => absurd hc h), if_pos hx]
    simp only [T.cuspEndCount_eq _ hl, Finset.sum_add_distrib, h1]

/-- Value.  On the torus with one puncture every edge has both of its ends at the puncture. -/
theorem cuspEndCount_torus (c : Cusp) (i : Fin 3) : puncturedTorus.cuspEndCount c i = 2 := by
  classical
  obtain ⟨a, b, h⟩ := torusLabel_surj i
  rw [puncturedTorus.cuspEndCount_eq c (a := a) (b := b) h,
    if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c a)),
    if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c b))]

/-- Value.  In the once-punctured monogon the boundary loop has two ends at the marked point and
none at the puncture, and the arc has one end at each. -/
theorem cuspEndCount_monogon :
    PuncturedPolygon.monogon.cuspEndCount (PuncturedPolygon.vertex 1 0) 0 = 2 ∧
      PuncturedPolygon.monogon.cuspEndCount (PuncturedPolygon.puncture 1) 0 = 0 ∧
      PuncturedPolygon.monogon.cuspEndCount (PuncturedPolygon.vertex 1 0) 1 = 1 ∧
      PuncturedPolygon.monogon.cuspEndCount (PuncturedPolygon.puncture 1) 1 = 1 := by
  classical
  have h0 : PuncturedPolygon.monogon.label
      s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.vertex 1 1) = some 0 := by
    rw [PuncturedPolygon.monogon_label, PuncturedPolygon.monogonLabel_vertex_vertex]
    simp
  have h1 : PuncturedPolygon.monogon.label
      s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.puncture 1) = some 1 := rfl
  have hp : ∀ n : ℤ, PuncturedPolygon.vertex 1 n ∉
      MulAction.orbit (Multiplicative ℤ) (PuncturedPolygon.puncture 1) := by
    rintro n ⟨g, hg⟩
    exact PuncturedPolygon.vertex_ne_puncture n hg.symm
  have hv : ∀ n : ℤ, PuncturedPolygon.vertex 1 n ∈
      MulAction.orbit (Multiplicative ℤ) (PuncturedPolygon.vertex 1 0) := fun n =>
    ⟨Multiplicative.ofAdd n, by simp [PuncturedPolygon.smul_vertex]⟩
  have hq : PuncturedPolygon.puncture 1 ∉
      MulAction.orbit (Multiplicative ℤ) (PuncturedPolygon.vertex 1 0) := by
    rintro ⟨g, hg⟩
    exact PuncturedPolygon.vertex_ne_puncture _ hg
  simp [cuspEndCount_eq _ _ h0, cuspEndCount_eq _ _ h1, hp, hv, hq, MulAction.mem_orbit_self]

/-- Non-example.  On the pentagon, where every cusp is its own puncture, no diagonal ends at the
vertex `1`. -/
theorem cuspEndCount_pentagon :
    (pentagon 0 true).cuspEndCount 1 5 = 0 ∧ (pentagon 0 true).cuspEndCount 1 6 = 0 ∧
      (pentagon 0 true).cuspEndCount 2 5 = 1 ∧ (pentagon 0 true).cuspEndCount 2 6 = 0 := by
  classical
  have h5 : (pentagon 0 true).label s(0, 2) = some 5 := rfl
  have h6 : (pentagon 0 true).label s(0, 3) = some 6 := rfl
  have key : ∀ x y : Fin 5, x ∈ MulAction.orbit (⊥ : Subgroup (Equiv.Perm (Fin 5))) y ↔ x = y := by
    intro x y
    refine ⟨fun ⟨g, hg⟩ => ?_, fun h => h ▸ MulAction.mem_orbit_self x⟩
    rw [Subsingleton.elim g 1] at hg
    exact ((one_smul _ y).symm.trans hg).symm
  simp [cuspEndCount_eq _ _ h5, cuspEndCount_eq _ _ h6, key]

/-- Example.  On the torus with one puncture every edge is an inner edge. -/
theorem torus_isInnerEdge (i : Fin 3) : puncturedTorus.IsInnerEdge i :=
  fun _ _ h => exists_sbtw_of_ne (IsEdge.ne (puncturedTorus.isEdge_of_label_eq_some h))

/-- Property.  The ends at a puncture pair to zero with the basis weight of an inner edge: the two
faces on the edge give opposite contributions. -/
theorem edgeForm_cuspEndCount_single [Fintype ι] [DecidableEq ι]
    (T : IdealTriangulation G p cusp ι) (c : C) {i : ι} (hi : T.IsInnerEdge i) :
    T.edgeForm (fun j => (T.cuspEndCount c j : ℤ)) (Pi.single i 1) = 0 := by
  classical
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ x y =>
    obtain ⟨v₁, v₃, hq⟩ := hi.exists_isLiftedSquare hs
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hq.2.2.1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hq.2.2.2.1
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hq.2.2.2.2.1
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hq.2.2.2.2.2.1
    rw [T.edgeForm_single_right]
    simp only [adjacency, hq.cornerCount_left hs ha hd, hq.cornerCount_right hs hb hf]
    push_cast
    simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [T.cuspEndCount_eq c ha, T.cuspEndCount_eq c hb, T.cuspEndCount_eq c hd,
      T.cuspEndCount_eq c hf]
    push_cast
    ring

/-- Property.  The weight `1` pairs to zero with the basis weight of an inner edge. -/
theorem edgeForm_one_single [Fintype ι] [DecidableEq ι]
    (T : IdealTriangulation G p cusp ι) {i : ι} (hi : T.IsInnerEdge i) :
    T.edgeForm (fun _ => 1) (Pi.single i 1) = 0 := by
  classical
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ x y =>
    obtain ⟨v₁, v₃, hq⟩ := hi.exists_isLiftedSquare hs
    rw [T.edgeForm_single_right]
    simp only [adjacency, mul_one, Finset.sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, hq.sum_cornerCount_right hs, hq.sum_cornerCount_left hs,
      sub_self]

section Centre

variable [Fintype ι] {R : Type*} [CommRing R]

/-- Without boundary, a weight that pairs to zero with the basis weights pairs to zero with every
weight on the inner edges. -/
theorem edgeFormInner_eq_zero_of_single [DecidableEq ι] (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) (K : ι → ℤ) (hK : ∀ i, T.edgeForm K (Pi.single i 1) = 0)
    (b : {i : ι // T.IsInnerEdge i} → ℤ) :
    T.edgeFormInner (fun j => K j.1) b = 0 ∧ T.edgeFormInner b (fun j => K j.1) = 0 := by
  have h1 : T.edgeForm K (T.innerExtend b) = 0 := by
    have hs : ∀ i, Pi.single i (T.innerExtend b i) =
        T.innerExtend b i • (Pi.single i 1 : ι → ℤ) := fun i => by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [← Finset.univ_sum_single (T.innerExtend b), map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hs, map_zsmul, hK i, smul_zero]
  have h2 : T.innerExtend (fun j => K j.1) = K := funext fun i => T.innerExtend_apply _ i (hall i)
  rw [edgeFormInner_apply, edgeFormInner_apply, h2, h1]
  refine ⟨rfl, ?_⟩
  rw [T.edgeForm_antisymm, h1, neg_zero]

/-- Property.  On a surface without boundary the element of a puncture is central. -/
theorem cuspElement_mem_center [IsDomain R] (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) (c : C) :
    T.cuspElement κ c ∈ Subalgebra.center R (T.InnerChekhovFock R κ) := by
  classical
  refine (e_mem_center_iff _).2 fun b => ?_
  obtain ⟨h1, h2⟩ := edgeFormInner_eq_zero_of_single T hall (fun j => (T.cuspEndCount c j : ℤ))
    (fun i => edgeForm_cuspEndCount_single T c (hall i)) b
  rw [h1, h2, sub_zero, zpow_zero]

/-- Property.  On a surface without boundary the element of the surface is central. -/
theorem surfaceElement_mem_center [IsDomain R] (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) :
    T.surfaceElement κ ∈ Subalgebra.center R (T.InnerChekhovFock R κ) := by
  classical
  refine (e_mem_center_iff _).2 fun b => ?_
  obtain ⟨h1, h2⟩ := edgeFormInner_eq_zero_of_single T hall (fun _ => 1)
    (fun i => edgeForm_one_single T (hall i)) b
  rw [h1, h2, sub_zero, zpow_zero]

/-- Property.  Without boundary the square of the element of the surface is the product of the
elements of the punctures, one cusp being taken over each, in any order. -/
theorem prod_cuspElement (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) (l : List C)
    (hl : ∀ i, (l.map fun c => T.cuspEndCount c i).sum = 2) :
    (l.map (T.cuspElement κ)).prod = T.surfaceElement κ * T.surfaceElement κ := by
  classical
  have key : ∀ m : List C, (m.map (T.cuspElement κ)).prod =
      e κ T.edgeFormInner fun i => ((m.map fun c => T.cuspEndCount c i.1).sum : ℕ) := by
    intro m
    induction m with
    | nil =>
      rw [List.map_nil, List.prod_nil]
      exact e_zero.symm
    | cons c m ih =>
      rw [List.map_cons, List.prod_cons, ih, cuspElement, e_mul_e,
        (edgeFormInner_eq_zero_of_single T hall (fun j => (T.cuspEndCount c j : ℤ))
          (fun i => edgeForm_cuspEndCount_single T c (hall i)) _).1, zpow_zero, Units.val_one,
        one_smul]
      congr 1
  rw [key, surfaceElement, e_mul_e, (edgeFormInner_eq_zero_of_single T hall (fun _ => 1)
    (fun i => edgeForm_one_single T (hall i)) _).1, zpow_zero, Units.val_one, one_smul]
  congr 1
  funext i
  simp [hl i.1]

/-- Value.  On the torus with one puncture the element of the surface is `κ² X₀ X₁ X₂`. -/
theorem surfaceElement_torus (κ : Rˣ) (h0 : puncturedTorus.IsInnerEdge 0)
    (h1 : puncturedTorus.IsInnerEdge 1) (h2 : puncturedTorus.IsInnerEdge 2) :
    puncturedTorus.surfaceElement κ = ((κ ^ (2 : ℤ) : Rˣ) : R) •
      (InnerChekhovFock.gen κ puncturedTorus 0 h0 * InnerChekhovFock.gen κ puncturedTorus 1 h1 *
        InnerChekhovFock.gen κ puncturedTorus 2 h2) := by
  classical
  have e01 : puncturedTorus.adjacency 0 1 = -2 := by rw [adjacency_puncturedTorus]; decide
  have e02 : puncturedTorus.adjacency 0 2 = 2 := by rw [adjacency_puncturedTorus]; decide
  have e12 : puncturedTorus.adjacency 1 2 = -2 := by rw [adjacency_puncturedTorus]; decide
  simp only [InnerChekhovFock.gen, e_mul_e, smul_mul_assoc, smul_smul, ← Units.val_mul,
    ← zpow_add, map_add, AddMonoidHom.add_apply, edgeFormInner_apply, innerExtend_single,
    edgeForm_single_single, e01, e02, e12]
  norm_num
  rw [surfaceElement]
  congr 1
  funext ⟨i, hi⟩
  simp only [Pi.add_apply, Pi.single_apply, Subtype.mk.injEq]
  fin_cases i <;> simp

/-- Value.  On the torus with one puncture the element of the puncture is the square of the
element of the surface. -/
theorem cuspElement_torus (κ : Rˣ) (hall : ∀ i, puncturedTorus.IsInnerEdge i) (c : Cusp) :
    puncturedTorus.cuspElement (R := R) κ c =
      puncturedTorus.surfaceElement κ * puncturedTorus.surfaceElement κ := by
  rw [← prod_cuspElement κ puncturedTorus hall [c] fun i => by simp [cuspEndCount_torus]]
  simp

/-- Non-example.  On the pentagon, a surface with boundary, the element of the vertex `2` is the
generator of the diagonal ending there, which is not central when `κ ^ 2 ≠ 1`. -/
theorem cuspElement_pentagon_not_mem_center [IsDomain R] (κ : Rˣ) (hκ : κ ^ (2 : ℤ) ≠ 1) :
    (pentagon 0 true).cuspElement κ 2 ∉
      Subalgebra.center R ((pentagon 0 true).InnerChekhovFock R κ) := by
  classical
  intro h
  have h5 : (pentagon 0 true).IsInnerEdge 5 := (pentagon_forall_exists_sbtw_iff 5).2 (Or.inl rfl)
  have h6 : (pentagon 0 true).IsInnerEdge 6 := (pentagon_forall_exists_sbtw_iff 6).2 (Or.inr rfl)
  have hk : (fun i : {i // (pentagon 0 true).IsInnerEdge i} =>
      ((pentagon 0 true).cuspEndCount 2 i.1 : ℤ)) = Pi.single ⟨5, h5⟩ 1 := by
    funext ⟨i, hi⟩
    obtain ⟨-, -, e5, e6⟩ := cuspEndCount_pentagon
    rcases (pentagon_forall_exists_sbtw_iff i).1 hi with rfl | rfl
    · simp [e5]
    · simp [e6]
  rw [cuspElement, hk] at h
  have hc := (e_mem_center_iff _).1 h (Pi.single ⟨6, h6⟩ 1)
  rw [edgeFormInner_apply, edgeFormInner_apply, innerExtend_single, innerExtend_single,
    edgeForm_single_single, edgeForm_single_single, pentagon_adjacency, pentagon_adjacency] at hc
  exact hκ hc

/-- Non-example.  On the pentagon the element of the surface is the Weyl ordered product of the
two diagonals, which is not central when `κ ^ 2 ≠ 1`. -/
theorem surfaceElement_pentagon_not_mem_center [IsDomain R] (κ : Rˣ) (hκ : κ ^ (2 : ℤ) ≠ 1) :
    (pentagon 0 true).surfaceElement κ ∉
      Subalgebra.center R ((pentagon 0 true).InnerChekhovFock R κ) := by
  classical
  intro h
  have h5 : (pentagon 0 true).IsInnerEdge 5 := (pentagon_forall_exists_sbtw_iff 5).2 (Or.inl rfl)
  have h6 : (pentagon 0 true).IsInnerEdge 6 := (pentagon_forall_exists_sbtw_iff 6).2 (Or.inr rfl)
  have hk : (fun _ => 1 : {i // (pentagon 0 true).IsInnerEdge i} → ℤ) =
      Pi.single ⟨5, h5⟩ 1 + Pi.single ⟨6, h6⟩ 1 := by
    funext ⟨i, hi⟩
    rcases (pentagon_forall_exists_sbtw_iff i).1 hi with rfl | rfl <;> simp
  rw [surfaceElement, hk] at h
  have hc := (e_mem_center_iff _).1 h (Pi.single ⟨6, h6⟩ 1)
  simp only [map_add, AddMonoidHom.add_apply, edgeFormInner_apply, innerExtend_single,
    edgeForm_single_single, pentagon_adjacency] at hc
  exact hκ hc

section Fractions

variable [IsDomain R]

/-- Value.  On the sphere with three punctures the element of the puncture under `∞` in the
fraction algebra is the image of the monomial with exponents `(0, 1, 1)`. -/
theorem cuspFraction_sphere_infty (κ : Rˣ) :
    thricePuncturedSphere.cuspFraction κ infty =
      toFractionField κ thricePuncturedSphere.edgeFormInner
        (e κ thricePuncturedSphere.edgeFormInner fun i => if i.1 = 0 then 0 else 1) :=
  congrArg (toFractionField κ _) (cuspElement_sphere κ).1

/-- Value.  On the torus with one puncture the element of the surface in the fraction algebra is
`κ² X₀ X₁ X₂`. -/
theorem surfaceFraction_torus (κ : Rˣ) (h0 : puncturedTorus.IsInnerEdge 0)
    (h1 : puncturedTorus.IsInnerEdge 1) (h2 : puncturedTorus.IsInnerEdge 2) :
    puncturedTorus.surfaceFraction κ = ((κ ^ (2 : ℤ) : Rˣ) : R) •
      (puncturedTorus.innerFractionGen κ 0 h0 * puncturedTorus.innerFractionGen κ 1 h1 *
        puncturedTorus.innerFractionGen κ 2 h2) := by
  rw [surfaceFraction, surfaceElement_torus κ h0 h1 h2, map_smul, map_mul, map_mul]
  rfl

/-- Property.  In the fraction algebra the element of a puncture is not zero and, without
boundary, commutes with every generator. -/
theorem cuspFraction_ne_zero_and_commute [DecidableEq ι] (κ : Rˣ)
    (T : IdealTriangulation G p cusp ι) (hall : ∀ i, T.IsInnerEdge i) (c : C) (i : ι) :
    T.cuspFraction κ c ≠ 0 ∧
      T.cuspFraction κ c * T.innerFractionGen κ i (hall i) =
        T.innerFractionGen κ i (hall i) * T.cuspFraction κ c := by
  refine ⟨toFractionField_ne_zero (e_ne_zero _), ?_⟩
  change toFractionField κ T.edgeFormInner (T.cuspElement κ c) *
      toFractionField κ T.edgeFormInner (InnerChekhovFock.gen κ T i (hall i)) =
    toFractionField κ T.edgeFormInner (InnerChekhovFock.gen κ T i (hall i)) *
      toFractionField κ T.edgeFormInner (T.cuspElement κ c)
  rw [← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.1 (cuspElement_mem_center κ T hall c) _]

/-- Property.  In the fraction algebra the element of the surface is not zero and, without
boundary, commutes with every fraction. -/
theorem surfaceFraction_ne_zero_and_commute (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) (X : T.InnerFractionAlgebra R κ) :
    T.surfaceFraction κ ≠ 0 ∧ Commute (T.surfaceFraction κ) X := by
  refine ⟨toFractionField_ne_zero (e_ne_zero _), ?_⟩
  have h : ∀ P, Commute (T.surfaceElement κ) P := fun P =>
    (Subalgebra.mem_center_iff.1 (surfaceElement_mem_center κ T hall) P).symm
  obtain ⟨P, Q, -, rfl⟩ := FractionField.exists_eq_mul_inv X
  exact ((h P).map _).mul_right ((h Q).map _).inv_right₀

/-- Non-example.  On the pentagon, a surface with boundary, the element of the surface does not
commute with the generator of a diagonal when `κ ^ 2 ≠ 1`. -/
theorem surfaceFraction_pentagon_not_commute (κ : Rˣ) (hκ : κ ^ (2 : ℤ) ≠ 1)
    (h5 : (pentagon 0 true).IsInnerEdge 5) :
    ¬ Commute ((pentagon 0 true).surfaceFraction κ)
      ((pentagon 0 true).innerFractionGen (R := R) κ 5 h5) := by
  classical
  intro h
  have h6 : (pentagon 0 true).IsInnerEdge 6 := (pentagon_forall_exists_sbtw_iff 6).2 (Or.inr rfl)
  have hk : (fun _ => 1 : {i // (pentagon 0 true).IsInnerEdge i} → ℤ) =
      Pi.single ⟨5, h5⟩ 1 + Pi.single ⟨6, h6⟩ 1 := by
    funext ⟨i, hi⟩
    rcases (pentagon_forall_exists_sbtw_iff i).1 hi with rfl | rfl <;> simp
  have h1 : InnerChekhovFock.gen (R := R) κ (pentagon 0 true) 5 h5 *
      (pentagon 0 true).surfaceElement κ =
      (pentagon 0 true).surfaceElement κ * InnerChekhovFock.gen κ (pentagon 0 true) 5 h5 :=
    toFractionField_injective (by rw [map_mul, map_mul]; exact h.eq.symm)
  rw [surfaceElement, hk] at h1
  have hc := (commute_e_iff _ _).1 h1
  simp only [map_add, AddMonoidHom.add_apply, edgeFormInner_apply, innerExtend_single,
    edgeForm_single_single, pentagon_adjacency] at hc
  exact hκ hc

/-- Value.  For every order `x` of the inner edges the element of the surface is the ordered product
of the generators times `κ ^ (-∑ a < b, σ a b)`, `σ` being the exponents of the commutation rules. -/
theorem surfaceFraction_eq_orderedProd [DecidableEq ι] (κ : Rˣ)
    (T : IdealTriangulation G p cusp ι) {n : ℕ} (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) :
    T.surfaceFraction κ =
      ((κ ^ (-∑ a, ∑ b ∈ Finset.Ioi a, T.adjacency (x a) (x b)) : Rˣ) : R) •
        (List.ofFn fun a => T.innerFractionGen κ (x a) (x a).2).prod :=
  Checks.CuspElements.surfaceFraction_eq_smul_prod κ T x

/-- Value.  For every order `x` of the inner edges the element of a puncture is the ordered product
of the powers of the generators whose exponents are the numbers of ends at the puncture, times a
power of `κ`. -/
theorem cuspFraction_eq_orderedProd [DecidableEq ι] (κ : Rˣ)
    (T : IdealTriangulation G p cusp ι) (c : C) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) :
    T.cuspFraction κ c = ((κ ^ (-∑ a, ∑ b ∈ Finset.Ioi a, (T.cuspEndCount c (x a) *
        T.cuspEndCount c (x b) * T.adjacency (x a) (x b) : ℤ)) : Rˣ) : R) •
      (List.ofFn fun a => T.innerFractionGen κ (x a) (x a).2 ^ T.cuspEndCount c (x a)).prod :=
  Checks.CuspElements.cuspFraction_eq_smul_prod κ T c x

/-- Property.  In the fraction algebra the product of the elements of the punctures is the square
of the element of the surface. -/
theorem prod_cuspFraction (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) (l : List C)
    (hl : ∀ i, (l.map fun c => T.cuspEndCount c i).sum = 2) :
    (l.map (T.cuspFraction κ)).prod = T.surfaceFraction κ * T.surfaceFraction κ := by
  have h := congrArg (toFractionField κ T.edgeFormInner) (prod_cuspElement κ T hall l hl)
  rw [map_list_prod, map_mul, List.map_map] at h
  exact h

section CoordinateChange

variable [DecidableEq ι] {κ : Rˣ} {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
  T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- A family of weights that follows re-indexings and diagonal exchanges gives monomials that the
coordinate changes carry to each other. -/
theorem map_monomial_weight (hΘ : IsCoordinateChange κ Θ)
    (hall : ∀ (T : IdealTriangulation G p cusp ι) i, T.IsInnerEdge i)
    (K : IdealTriangulation G p cusp ι → ι → ℤ)
    (hKflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
      T.flipMap i (K T') = K T ∧ T.edgeForm (K T) (Pi.single i 1) = 0)
    (hKre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      K (T.reindex α) h = K T (α h))
    (T₀ T : IdealTriangulation G p cusp ι) :
    Θ T₀ T (toFractionField κ T.edgeFormInner (e κ T.edgeFormInner fun j => K T j.1)) =
      toFractionField κ T₀.edgeFormInner (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
  have := T₀.isFareyAction
  have hK : ∀ T : IdealTriangulation G p cusp ι, T.innerExtend (fun j => K T j.1) = K T := fun T =>
    innerExtend_comp_val T fun h hh => absurd (hall T h) hh
  have hre : ∀ (U U' : IdealTriangulation G p cusp ι) (β : Equiv.Perm ι), U' = U.reindex β →
      Θ U U' (toFractionField κ U'.edgeFormInner (e κ U'.edgeFormInner fun j => K U' j.1)) =
        toFractionField κ U.edgeFormInner (e κ U.edgeFormInner fun j => K U j.1) := by
    rintro U U' β rfl
    exact hΘ.map_monomial_of_reindex U β fun h => by rw [hK, hK, hKre]
  have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T₀ U →
      Θ T₀ U (toFractionField κ U.edgeFormInner (e κ U.edgeFormInner fun j => K U j.1)) =
        toFractionField κ T₀.edgeFormInner (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
    intro U hU
    induction hU with
    | refl => exact hΘ.1 _ _
    | @tail U U' _ hstep ih =>
      obtain ⟨i, hf⟩ := hstep
      obtain ⟨h1, h2⟩ := hKflip U U' i hf
      exact (hΘ.2.1 T₀ U U' _).trans ((congrArg (Θ T₀ U)
        (hΘ.map_monomial_of_flip hf (by rw [hK, hK, h1]) (by rw [hK, h2]))).trans ih)
  obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T₀ T
  exact (hΘ.2.1 T₀ (T.reindex α) T _).trans ((congrArg (Θ T₀ (T.reindex α))
    (hre (T.reindex α) T α⁻¹ (eq_reindex_inv_of_eq_reindex rfl))).trans (hgen _ hpath))

/-- Property.  Without boundary the coordinate changes carry the element of a puncture of one
triangulation to that of the other. -/
theorem map_cuspFraction (hΘ : IsCoordinateChange κ Θ)
    (hall : ∀ (T : IdealTriangulation G p cusp ι) i, T.IsInnerEdge i)
    (T₀ T : IdealTriangulation G p cusp ι) (c : C) :
    Θ T₀ T (T.cuspFraction κ c) = T₀.cuspFraction κ c := by
  classical
  have := T₀.isFareyAction
  have hK : ∀ (U : IdealTriangulation G p cusp ι) (a b : C) (h : ι), U.label s(a, b) = some h →
      (U.cuspEndCount c h : ℤ) = (if a ∈ MulAction.orbit G c then 1 else 0) +
        (if b ∈ MulAction.orbit G c then 1 else 0) := fun U a b h hab => by
    rw [U.cuspEndCount_eq c hab]
    push_cast
    rfl
  refine map_monomial_weight hΘ hall (fun U h => (U.cuspEndCount c h : ℤ))
    (fun U U' i hf => ⟨hf.flipMap_ends (hK U) (hK U'), hf.edgeForm_ends (hK U)⟩)
    (fun U α h => ?_) T₀ T
  obtain ⟨s, hs⟩ := U.exists_label_eq (α h)
  induction s using Sym2.ind with
  | _ a b => rw [hK _ a b h ((label_reindex_eq_some_iff U α _ h).2 hs), hK U a b (α h) hs]

/-- Property.  Without boundary the coordinate changes carry the element of the surface of one
triangulation to that of the other. -/
theorem map_surfaceFraction (hΘ : IsCoordinateChange κ Θ)
    (hall : ∀ (T : IdealTriangulation G p cusp ι) i, T.IsInnerEdge i)
    (T₀ T : IdealTriangulation G p cusp ι) :
    Θ T₀ T (T.surfaceFraction κ) = T₀.surfaceFraction κ := by
  have := T₀.isFareyAction
  exact map_monomial_weight hΘ hall (fun _ _ => 1)
    (fun U U' i hf => ⟨hf.flipMap_one, hf.edgeForm_one⟩) (fun _ _ _ => rfl) T₀ T

end CoordinateChange

end Fractions

end Centre

end CuspElementsSanity

end FareySet

end
