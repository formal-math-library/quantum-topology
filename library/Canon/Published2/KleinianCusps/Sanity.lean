/-
Tests for the action of a Kleinian group on its cusps, for families of horoballs, and for the cusp
compactifications of conjugate groups.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Published2.KleinianCusps

/-!
# Cusps of a Kleinian group: tests

An element acts on the cusps by each of its matrices, the orbits are the points that are added in
the cusp compactification, and the group of all Möbius transformations exchanges `0` and `∞`. Every
oriented manifold with a basis of its cusps has a family of horoballs, the points above a height are
one for the group of the translations by integers, and the group of all Möbius transformations has
none. Points of one horoball that are equivalent are so under the stabiliser of the cusp.
The homeomorphism for conjugate groups has the values of the Möbius transformation.
-/

namespace Published2.KleinianCuspsTests

open Hyperbolic KleinianCusps Set
open scoped MatrixGroups OnePoint Pointwise

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-! ### The action on the cusps -/

/-- An element acts by each matrix that has it as its isometry. -/
theorem cuspAction_apply (hΓ : Γ ≤ orientationPreserving) (γ : Γ) {g : SL(2, ℂ)}
    (hg : moebius g = γ) (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    ((cuspAction hΓ).smul γ p : OnePoint ℂ) = moebiusAtInfinity g p :=
  SiteCells.moebiusAtInfinity_eq_of_moebius_eq ((hΓ γ.2).choose_spec.trans hg.symm) p

/-- Two cusps lie in one orbit exactly when they give one point of the cusp compactification. -/
theorem exists_smul_eq_iff (hΓ : Γ ≤ orientationPreserving)
    (p q : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    (∃ γ, (cuspAction hΓ).smul γ p = q) ↔
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) =
        CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) := by
  rw [CuspCompactification.mk_eq_mk_iff hΓ]
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨g, hg⟩ := hΓ γ.2
    exact ⟨g, hg ▸ γ.2, congrArg Sum.inr (Subtype.ext (cuspAction_apply hΓ γ hg p).symm)⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨_, hg⟩, Subtype.ext ((cuspAction_apply hΓ ⟨_, hg⟩ rfl p).trans
      (congrArg Subtype.val (Sum.inr_injective h)))⟩

/-- Every point at infinity is a cusp of the group of all Möbius transformations. -/
theorem isParabolicFixedPoint_all (p : OnePoint ℂ) :
    IsParabolicFixedPoint orientationPreserving p := by
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq p
  have h : IsParabolicFixedPoint orientationPreserving ∞ := by
    refine ⟨translationMatrix 1, ⟨_, rfl⟩, ⟨fun ⟨c, hc⟩ => ?_, ?_⟩, ?_⟩
    · simpa [translationMatrix] using congrFun (congrFun hc 0) 1
    · rw [Matrix.discr_fin_two, Matrix.trace_fin_two]
      norm_num [Matrix.det_fin_two, translationMatrix]
    · exact OnePoint.smul_infty_eq_self_iff.2 rfl
  exact CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (MonoidHom.mem_range.2 ⟨g, rfl⟩) h

/-- The group of all Möbius transformations has one orbit of cusps. -/
theorem exists_smul_eq_all
    (p q : {p : OnePoint ℂ // IsParabolicFixedPoint orientationPreserving p}) :
    ∃ γ, (cuspAction le_rfl).smul γ p = q := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq p.1
  obtain ⟨h, hh⟩ := exists_moebiusAtInfinity_infty_eq q.1
  refine ⟨⟨moebius (h * g⁻¹), _, rfl⟩, Subtype.ext ?_⟩
  rw [cuspAction_apply le_rfl _ rfl, moebiusAtInfinity_mul, ← hg, moebiusAtInfinity_inv_apply, hh]

/-! ### Families of horoballs -/

/-- An oriented manifold with a basis of its cusps has a family of disjoint horoballs at them. -/
theorem exists_isHoroballFamily {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : S.IsOriented) {k : ℕ} (C : S.CuspBasis k) : ∃ B, IsHoroballFamily S.Γ B := by
  obtain ⟨g, a, b, h⟩ := C.isCuspBasis.exists_isCuspCoordinates
  have key {A A' : SL(2, ℂ)} {i j : Fin k} (hA : moebius A ∈ S.Γ) (hA' : moebius A' ∈ S.Γ)
      (e : moebiusAtInfinity (A * g i) ∞ = moebiusAtInfinity (A' * g j) ∞) :
      horoball (A * g i) = horoball (A' * g j) := by
    obtain ⟨rfl, hm⟩ := h.eq_of_centre_eq (i := i) (j := j) (A := A'⁻¹ * A)
      (by rw [map_mul, map_inv]; exact S.Γ.mul_mem (S.Γ.inv_mem hA') hA)
      (by rw [mul_assoc, moebiusAtInfinity_mul, e, moebiusAtInfinity_mul A',
        moebiusAtInfinity_inv_apply])
    have := image_horoball_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hm
    rw [← moebius_image_horoball A', ← this, moebius_image_horoball, moebius_image_horoball,
      ← mul_assoc, mul_inv_cancel_left]
  choose A i hA hc using fun p : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p} =>
    h.exists_centre_eq hS p.2
  refine ⟨fun p => horoball (A p * g (i p)), fun p => ⟨_, hc p, rfl⟩, fun G p q hG e => ?_,
    fun p q hpq => disjoint_left.2 fun x hx hx' => hpq (Subtype.ext ?_)⟩
  · rw [moebius_image_horoball, ← mul_assoc]
    refine key (by rw [map_mul]; exact S.Γ.mul_mem hG (hA p)) (hA q) ?_
    rw [mul_assoc, moebiusAtInfinity_mul, hc, hc, e]
  · rw [← moebius_image_horoball] at hx hx'
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, e⟩ := hx'
    have hm := S.Γ.mul_mem (S.Γ.inv_mem (hA q)) (hA p)
    obtain ⟨hij, hcl⟩ := h.eq_of_nonempty (i p) (i q) _ hm
      ⟨z, ⟨y, hy, (congrArg (moebius (A q)).symm e.symm).trans
        ((moebius (A q)).symm_apply_apply z)⟩, hz⟩
    have := image_horoball_of_mem_closure (h.shift_meridian (i p)) (h.shift_longitude (i p)) hcl
    rw [← map_inv, ← map_mul, moebius_image_horoball] at this
    have := moebiusAtInfinity_infty_eq_of_horoball_eq this
    rw [mul_assoc, moebiusAtInfinity_mul, hc] at this
    rw [← hc q, moebiusAtInfinity_mul, ← hij, ← this, ← moebiusAtInfinity_mul, mul_inv_cancel,
      moebiusAtInfinity_one]

/-- Points of one horoball that an element of the group carries to one another are so by an element
that fixes the cusp, so the horoballs give embedded neighbourhoods of the cusps of the quotient. -/
theorem smul_eq_of_mem {B} (h : IsHoroballFamily Γ B) {g : SL(2, ℂ)} (hg : moebius g ∈ Γ)
    {p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}} {x : UpperHalfSpace} (hx : x ∈ B p)
    (hgx : moebius g x ∈ B p) : moebiusAtInfinity g p = p := by
  by_contra hne
  let q : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p} :=
    ⟨moebiusAtInfinity g p, CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity hg p.2⟩
  refine disjoint_left.1 (h.disjoint (i := q) fun e => hne (congrArg Subtype.val e)) ?_ hgx
  exact h.image_eq g p q hg rfl ▸ mem_image_of_mem _ hx

/-- Example. For the group of the translations by integers `∞` is the one cusp, and the points above
a height are a family. -/
theorem isHoroballFamily_zpowers {c : ℝ} (hc : 0 < c) :
    IsHoroballFamily (Subgroup.zpowers (translation 1)) fun _ => {x | c < x.t} := by
  have h (p : {p : OnePoint ℂ // IsParabolicFixedPoint (Subgroup.zpowers (translation 1)) p}) :
      p.1 = ∞ := by
    obtain ⟨p, g, hg, hpar, hfix⟩ := p
    obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 hg
    have hg' : moebiusAtInfinity g ∞ = ∞ := (SiteCells.moebiusAtInfinity_eq_of_moebius_eq
      ((eq_translation_iff.2 hn).trans (moebius_translationMatrix _).symm) ∞).trans
        (OnePoint.smul_infty_eq_self_iff.2 rfl)
    have h2 : (Matrix.SpecialLinearGroup.toGL g).IsParabolic := hpar
    exact (h2.smul_eq_self_iff.1 hfix).trans (h2.smul_eq_self_iff.1 hg').symm
  refine ⟨fun p => ⟨dilationMatrix c hc, ?_, ?_⟩, fun g p q hg _ => ?_, fun p q hpq => ?_⟩
  · rw [h]
    exact OnePoint.smul_infty_eq_self_iff.2 rfl
  · have := horoball_mul_dilationMatrix 1 c hc
    simpa using this.symm
  · obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 hg
    exact image_setOf_lt_t_of_forall_t_eq _ (fun x => by rw [hn]; rfl) c
  · exact (hpq (Subtype.ext ((h p).trans (h q).symm))).elim

/-- A group with the cusp `∞` that contains a dilation has no family of horoballs. -/
theorem not_isHoroballFamily_of_dilation (hp : IsParabolicFixedPoint Γ ∞)
    (hd : moebius (dilationMatrix 2 two_pos) ∈ Γ) (B) : ¬ IsHoroballFamily Γ B := by
  intro h
  obtain ⟨A, hA', hA⟩ := h.isHoroball ⟨∞, hp⟩
  obtain ⟨c, hc, e⟩ := exists_horoball_eq_of_infty_eq (B := 1)
    (hA'.trans (moebiusAtInfinity_one ∞).symm)
  have := h.image_eq _ ⟨∞, hp⟩ ⟨∞, hp⟩ hd (OnePoint.smul_infty_eq_self_iff.2 rfl)
  rw [hA, e] at this
  simp only [one_smul, image_id'] at this
  have := (image_dilationMatrix_smul_setOf_lt 2 two_pos c).symm.trans this
  have hx : UpperHalfSpace.mk 0 (3 / 2 * c) (by positivity) ∈ {x : UpperHalfSpace | c < x.t} := by
    change c < 3 / 2 * c
    linarith
  rw [← this] at hx
  change 2 * c < 3 / 2 * c at hx
  linarith

/-! ### Conjugate groups -/

/-- The value at the class of a point of hyperbolic space. -/
theorem conjHomeomorph_ofPoint (g : SL(2, ℂ)) (x : UpperHalfSpace) :
    conjHomeomorph (Γ := Γ) g (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (moebius g x)) :=
  rfl

/-- The value at the class of a cusp. -/
theorem exists_conjHomeomorph_ofCusp (g : SL(2, ℂ))
    (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    ∃ h, conjHomeomorph g (CuspCompactification.mk (CuspidalHalfSpace.ofCusp p)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨moebiusAtInfinity g p, h⟩) :=
  ⟨_, rfl⟩

/-- The inverse has the values of the inverse Möbius transformation. -/
theorem conjHomeomorph_symm_ofPoint (g : SL(2, ℂ)) (x : UpperHalfSpace) :
    (conjHomeomorph (Γ := Γ) g).symm
        (CuspCompactification.mk (CuspidalHalfSpace.ofPoint (moebius g x))) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint x) :=
  (conjHomeomorph g).symm_apply_eq.2 (conjHomeomorph_ofPoint g x).symm

end Published2.KleinianCuspsTests
