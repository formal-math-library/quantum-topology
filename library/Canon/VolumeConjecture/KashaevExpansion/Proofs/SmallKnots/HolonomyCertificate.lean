/-
Certified representations of a Wirtinger group onto the group of a certified gluing.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.UpperProduct
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate
import Mathlib.GroupTheory.Finiteness

/-!
# Certified surjections of a Wirtinger group onto the group of a gluing

For a diagram and a certified gluing the data are, for each edge-end a word in the pairings, for
each pairing a word in the edge-ends, and a frame in which the meridian and the parallel of one
visit are translations.  The kernel tests the Wirtinger relations up to sign, that the words give
back the pairings, and the side of the real axis on which the translation of the parallel lies.
Twisting the parallel by meridians changes that translation by an integer only, so the side is
that of the longitude.

## Main definitions

* `VolumeConjecture.Expansion.HolonomyData`: the data.
* `VolumeConjecture.Expansion.HolonomyData.isValid`: the tests.

## Main results

* `VolumeConjecture.Expansion.HolonomyData.exists_surjection`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Canon Canon.UpperHalfSpace3

/-- The Wirtinger group is finitely generated. -/
instance wirtingerGroup_fg (D : LinkDiagram) : Group.FG D.WirtingerGroup :=
  Group.fg_of_surjective (f := PresentedGroup.mk D.wirtingerRels)
    (PresentedGroup.mk_surjective _)

namespace GluingData

variable {n : ℕ} (G : GluingData n) {u : ℂ}

/-- The matrix data stand for the isometry: a matrix of determinant one after division by the
denominator, whose Poincaré extension it is. -/
def Represents (u : ℂ) (P : MatrixData) (g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : Prop :=
  (P.den : ℂ) ≠ 0 ∧
    ∃ A : SL(2, ℂ), A.1 = (P.den : ℂ)⁻¹ • P.value u ∧ toIsometryEquiv A = g

variable {G}

/-- The identity data stand for the identity. -/
theorem represents_one : Represents u MatrixData.one 1 := by
  refine ⟨by simp [MatrixData.one], 1, ?_, map_one _⟩
  ext r c
  fin_cases r <;> fin_cases c <;> simp [MatrixData.one, MatrixData.value]

/-- Products of data stand for products. -/
theorem Represents.mul (hu : G.root.IsRoot u) {P Q : MatrixData}
    {g h : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hP : Represents u P g) (hQ : Represents u Q h) :
    Represents u (G.matMul P Q) (g * h) := by
  obtain ⟨hne, A, hA, rfl⟩ := hP
  obtain ⟨hne', B, hB, rfl⟩ := hQ
  refine ⟨by simp [matMul, hne, hne'], A * B, ?_, map_mul _ _ _⟩
  rw [SpecialLinearGroup.coe_mul, hA, hB, value_matMul hu]
  simp [matMul, smul_smul, mul_comm]

/-- Adjugates stand for inverses. -/
theorem Represents.adj {P : MatrixData} {g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (hP : Represents u P g) : Represents u P.adj g⁻¹ := by
  obtain ⟨hne, A, hA, rfl⟩ := hP
  refine ⟨by simpa [MatrixData.adj] using hne, A⁻¹, ?_, map_inv _ _⟩
  rw [SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_smul, value_adj]
  simp [MatrixData.adj]

/-- Data equal up to sign stand for one isometry. -/
theorem Represents.eq_of_eqUpToSign {P Q : MatrixData}
    {g h : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hP : Represents u P g) (hQ : Represents u Q h)
    (e : eqUpToSign P Q = true) : g = h := by
  obtain ⟨hne, A, hA, rfl⟩ := hP
  obtain ⟨hne', B, hB, rfl⟩ := hQ
  obtain ⟨s, hs, e⟩ := value_of_eqUpToSign (u := u) e
  have key : A.1 = s • B.1 := by
    refine smul_right_injective _ (mul_ne_zero hne hne') ?_
    simp only [hA, hB, smul_smul]
    rw [show (P.den : ℂ) * Q.den * (P.den : ℂ)⁻¹ = Q.den by field_simp,
      show (P.den : ℂ) * Q.den * (s * (Q.den : ℂ)⁻¹) = s * P.den by field_simp, e]
  rcases hs with rfl | rfl
  · exact congrArg _ (Subtype.ext (by simpa using key))
  · rw [← toIsometryEquiv_neg B]
    exact congrArg _ (Subtype.ext (by simp [SpecialLinearGroup.coe_neg, key]))

/-- The data of a pairing stand for it. -/
theorem IsValid.represents_pairing (hV : G.IsValid) (hu : G.root.IsRoot u) (i : Fin n) (a : Fin 4) :
    Represents u (G.pairing i a) ((G.gluing u).pairingIsometry i a) :=
  ⟨(hV.coe_pairing hu i a).1, _, (hV.coe_pairing hu i a).2, rfl⟩

end GluingData

/-- Data for a surjection of the Wirtinger group of a diagram onto the group of a gluing of `n`
tetrahedra. -/
structure HolonomyData (n : ℕ) (D : LinkDiagram) where
  /-- For each edge-end a word in the pairings. -/
  arcWord : Fin D.numCrossings × Fin 4 → List (Fin n × Fin 4)
  /-- For each pairing a word in the edge-ends, `false` marking inverses. -/
  pairWord : Fin n → Fin 4 → List ((Fin D.numCrossings × Fin 4) × Bool)
  /-- The visit that gives the meridian and the parallel. -/
  start : Fin D.numCrossings × Bool
  /-- The number of visits. -/
  period : ℕ
  /-- The columns of the frame. -/
  frame : MatrixData
  /-- The denominator of the translation of the parallel. -/
  shiftDen : ℤ
  /-- The numerator of the translation of the parallel. -/
  shift : List ℤ

namespace HolonomyData

variable {n : ℕ} {D : LinkDiagram} (C : HolonomyData n D) (G : GluingData n)

/-- The matrix of an edge-end. -/
def arcMatrix (x : Fin D.numCrossings × Fin 4) : MatrixData :=
  (C.arcWord x).foldr (fun q P => G.matMul (G.pairing q.1 q.2) P) MatrixData.one

/-- The matrix of a letter in the edge-ends. -/
def letter (p : (Fin D.numCrossings × Fin 4) × Bool) : MatrixData :=
  if p.2 then C.arcMatrix G p.1 else (C.arcMatrix G p.1).adj

/-- The product of the upper arcs met in the first visits. -/
def upperMatrix : ℕ → MatrixData
  | 0 => MatrixData.one
  | j + 1 =>
    let v := D.nextVisit^[j + 1] C.start
    if v.2 then upperMatrix j
    else G.matMul (C.letter G ((v.1, 1), D.isPositive v.1)) (upperMatrix j)

/-- The test of the Wirtinger relations. -/
def relationTest : Bool :=
  decide (∀ x, GluingData.eqUpToSign (C.arcMatrix G (D.edge x)) (C.arcMatrix G x) = true) &&
  decide (∀ c, GluingData.eqUpToSign (C.arcMatrix G (c, 1)) (C.arcMatrix G (c, 3)) = true ∧
    GluingData.eqUpToSign (C.arcMatrix G (c, 2))
      (G.matMul (G.matMul (C.letter G ((c, 1), D.isPositive c)) (C.arcMatrix G (c, 0)))
        (C.letter G ((c, 1), !D.isPositive c))) = true)

/-- The test that the words give back the pairings. -/
def pairTest : Bool :=
  decide (∀ i a, GluingData.eqUpToSign (G.pairing i a)
    ((C.pairWord i a).foldr (fun p P => G.matMul (C.letter G p) P) MatrixData.one) = true)

/-- The test of the translations in the frame. -/
def peripheralTest : Bool :=
  decide (0 < C.period ∧ D.nextVisit^[C.period] C.start = C.start ∧
    ∀ j < C.period, 0 < j → D.nextVisit^[j] C.start ≠ C.start) &&
  decide (C.frame.den ≠ 0 ∧ 0 < C.shiftDen) &&
  (G.root.eltBall (RootData.subElt (G.root.mulElt C.frame.a C.frame.d)
    (G.root.mulElt C.frame.b C.frame.c))).neZero &&
  GluingData.eqUpToSign
    (G.matMul (C.arcMatrix G (C.start.1, D.outSlot C.start.1 C.start.2)) C.frame)
    (G.matMul C.frame ⟨1, [1], [1], [], [1]⟩) &&
  GluingData.eqUpToSign (G.matMul (C.upperMatrix G C.period) C.frame)
    (G.matMul C.frame ⟨C.shiftDen, [C.shiftDen], C.shift, [], [C.shiftDen]⟩) &&
  (G.root.eltBall C.shift).imNeg

/-- All the tests. -/
def isValid : Bool :=
  C.relationTest G && C.pairTest G && C.peripheralTest G

variable {C G} {u : ℂ}

/-- The isometry of an edge-end. -/
def arcIsometry (C : HolonomyData n D) (G : GluingData n) (u : ℂ)
    (x : Fin D.numCrossings × Fin 4) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  ((C.arcWord x).map fun q => (G.gluing u).pairingIsometry q.1 q.2).prod

/-- The data of an edge-end stand for its isometry. -/
theorem represents_arcMatrix (hV : G.IsValid) (hu : G.root.IsRoot u)
    (x : Fin D.numCrossings × Fin 4) :
    GluingData.Represents u (C.arcMatrix G x) (C.arcIsometry G u x) := by
  unfold arcMatrix arcIsometry
  induction C.arcWord x with
  | nil => exact GluingData.represents_one
  | cons q l ih => exact (hV.represents_pairing hu q.1 q.2).mul hu ih

/-- The data of a letter stand for the isometry or its inverse. -/
theorem represents_letter (hV : G.IsValid) (hu : G.root.IsRoot u)
    (p : (Fin D.numCrossings × Fin 4) × Bool) :
    GluingData.Represents u (C.letter G p)
      (if p.2 then C.arcIsometry G u p.1 else (C.arcIsometry G u p.1)⁻¹) := by
  unfold letter
  split_ifs
  · exact represents_arcMatrix hV hu _
  · exact (represents_arcMatrix hV hu _).adj

/-- The data of the upper arcs stand for their product. -/
theorem represents_upperMatrix (hV : G.IsValid) (hu : G.root.IsRoot u) : ∀ j,
    GluingData.Represents u (C.upperMatrix G j) (D.upperProduct (C.arcIsometry G u) C.start j)
  | 0 => GluingData.represents_one
  | j + 1 => by
    have ih := represents_upperMatrix hV hu j
    rw [LinkDiagram.upperProduct_succ, upperMatrix, LinkDiagram.longitudeExponent]
    generalize D.nextVisit^[j + 1] C.start = v
    obtain ⟨c, b⟩ := v
    cases b
    · have h := (represents_letter (C := C) hV hu ((c, 1), D.isPositive c)).mul hu ih
      cases hp : D.isPositive c <;> simpa [hp, LinkDiagram.sign] using h
    · simpa using ih

/-- A product that commutes with the frame up to the translation is that translation in the
frame. -/
theorem eq_frame_translation (hu : G.root.IsRoot u) {P F T : MatrixData}
    {g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hP : GluingData.Represents u P g)
    (hF : (F.den : ℂ) ≠ 0) {t : ℂ} (hT : (T.den : ℂ) ≠ 0)
    (hT' : (T.den : ℂ)⁻¹ • T.value u = !![1, t; 0, 1]) {b : SL(2, ℂ)} {k : ℂ} (hk : k ≠ 0)
    (hb : b.1 = k • F.value u)
    (e : GluingData.eqUpToSign (G.matMul P F) (G.matMul F T) = true) :
    g = toIsometryEquiv (b * translationMatrix t * b⁻¹) := by
  obtain ⟨hne, A, hA, rfl⟩ := hP
  obtain ⟨s, hs, e⟩ := GluingData.value_of_eqUpToSign (u := u) e
  rw [GluingData.value_matMul hu, GluingData.value_matMul hu] at e
  simp only [GluingData.matMul, Int.cast_mul] at e
  have e' : (A * b).1 = s • (b * translationMatrix t).1 := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, translationMatrix_coe, ← hT', hA,
      hb]
    refine smul_right_injective _ (mul_ne_zero (mul_ne_zero hne hT) hF) ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have := congrArg (k • ·) e
    simp only [smul_smul] at this
    convert this using 2 <;> field_simp
  rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, ← map_mul]
  rcases hs with rfl | rfl
  · exact congrArg _ (Subtype.ext (by simpa using e'))
  · rw [← toIsometryEquiv_neg (b * translationMatrix t)]
    exact congrArg _ (Subtype.ext (by simp only [SpecialLinearGroup.coe_neg, e', neg_one_smul]))

open Hyperbolic in
/-- **The certified surjection.** -/
theorem exists_surjection (hV : G.IsValid) (hu : G.root.IsRoot u) (hC : C.isValid G = true)
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (hΓ : otherGroup Γ = (G.gluing u).group) :
    ∃ (ρ₀ : D.WirtingerGroup →* Γ) (b : SL(2, ℂ)) (τ₀ : ℂ), Function.Surjective ρ₀ ∧
      τ₀.im < 0 ∧ C.period = Function.minimalPeriod D.nextVisit C.start ∧
      (ρ₀ (D.arcGen (C.start.1, D.outSlot C.start.1 C.start.2))).1 =
        moebius b * translation 1 * (moebius b)⁻¹ ∧
      (ρ₀ (D.upperProduct D.arcGen C.start C.period)).1 =
        moebius b * translation τ₀ * (moebius b)⁻¹ := by
  simp only [isValid, relationTest, pairTest, peripheralTest, Bool.and_eq_true,
    decide_eq_true_eq] at hC
  obtain ⟨⟨⟨hedge, hcross⟩, hpair⟩,
    ⟨⟨⟨⟨⟨hN, hper, hmin⟩, hFden, hden⟩, hdet⟩, hmer⟩, hpar⟩, himn⟩ := hC
  set g := C.arcIsometry G u with hg
  have hr := fun x => represents_arcMatrix (C := C) hV hu x
  have hlab : D.IsWirtingerLabelling g := by
    refine ⟨fun x => (hr _).eq_of_eqUpToSign (hr x) (hedge x),
      fun c => (hr _).eq_of_eqUpToSign (hr _) (hcross c).1, fun c => ?_⟩
    have h := (hr (c, 2)).eq_of_eqUpToSign (((represents_letter hV hu _).mul hu (hr (c, 0))).mul hu
      (represents_letter hV hu _)) (hcross c).2
    cases hc : D.isPositive c <;> simpa [hc] using h
  set G' := (G.gluing u).group
  have hmem : ∀ x, g x ∈ G' := fun x => list_prod_mem fun y hy => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
    exact Subgroup.subset_closure ⟨q, rfl⟩
  have hlab' : D.IsWirtingerLabelling fun x => (⟨g x, hmem x⟩ : G') :=
    ⟨fun x => Subtype.ext (hlab.edge x), fun c => Subtype.ext (hlab.upper c), fun c =>
      Subtype.ext (by
        rw [apply_ite Subtype.val]
        exact hlab.lower c)⟩
  let φ : D.WirtingerGroup →* G' := hlab'.hom fun _ => 1
  have hφ : ∀ x, ((φ (D.arcGen x) : G') : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) = g x := fun x => by
    simp [φ]
  have hsurj : Function.Surjective φ := by
    let ψ := G'.subtype.comp φ
    have hle : G' ≤ ψ.range := by
      rw [show G' = Subgroup.closure _ from rfl, Subgroup.closure_le]
      rintro _ ⟨⟨i, a⟩, rfl⟩
      have h : ∀ l : List ((Fin D.numCrossings × Fin 4) × Bool), ∃ w, GluingData.Represents u
          (l.foldr (fun p P => G.matMul (C.letter G p) P) MatrixData.one) (ψ w) := by
        intro l
        induction l with
        | nil => exact ⟨1, by rw [map_one]; exact GluingData.represents_one⟩
        | cons p l ih =>
          obtain ⟨w, hw⟩ := ih
          refine ⟨(if p.2 then D.arcGen p.1 else (D.arcGen p.1)⁻¹) * w, ?_⟩
          have h := (represents_letter (C := C) hV hu p).mul hu hw
          cases hp : p.2 <;> simpa [hp, ψ, hφ] using h
      obtain ⟨w, hw⟩ := h (C.pairWord i a)
      exact ⟨w, ((hV.represents_pairing hu i a).eq_of_eqUpToSign hw (hpair i a)).symm⟩
    intro y
    obtain ⟨w, hw⟩ := hle y.2
    exact ⟨w, Subtype.ext hw⟩
  -- the frame as a matrix of determinant one
  set F := C.frame.value u with hF
  have hFdet : F.det ≠ 0 := by
    have h := (hu.contains_eltBall _).ne_zero hdet
    simp [RootData.coeffValue_subElt, hu.coeffValue_mulElt] at h
    simpa [hF, MatrixData.value, det_fin_two] using h
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_eq_mul_self F.det
  have hk0 : k ≠ 0 := fun h0 => hFdet (by rw [hk, h0, mul_zero])
  let b : SL(2, ℂ) := ⟨k⁻¹ • F, by
    rw [Matrix.det_smul, Fintype.card_fin, hk]
    field_simp⟩
  have hd : (C.shiftDen : ℂ) ≠ 0 := Int.cast_ne_zero.2 hden.ne'
  set τ₀ : ℂ := coeffValue u C.shift / C.shiftDen with hτ
  have hperiod : C.period = Function.minimalPeriod D.nextVisit C.start :=
    le_antisymm (not_lt.1 fun hlt => hmin _ hlt
        (Function.IsPeriodicPt.minimalPeriod_pos hN hper) Function.iterate_minimalPeriod)
      (Function.IsPeriodicPt.minimalPeriod_le hN hper)
  have h1 := eq_frame_translation (T := ⟨1, [1], [1], [], [1]⟩) (t := 1) (b := b) hu
    (hr (C.start.1, D.outSlot C.start.1 C.start.2)) (Int.cast_ne_zero.2 hFden) (by simp)
    (by simp [MatrixData.value]) (inv_ne_zero hk0) rfl hmer
  have h2 := eq_frame_translation
    (T := ⟨C.shiftDen, [C.shiftDen], C.shift, [], [C.shiftDen]⟩) (t := τ₀) (b := b) hu
    (represents_upperMatrix (C := C) hV hu C.period) (Int.cast_ne_zero.2 hFden) hd (by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [MatrixData.value, hτ, hd, div_eq_inv_mul])
    (inv_ne_zero hk0) rfl hpar
  have htr : ∀ t, isometryGroupEquiv (moebius b * translation t * (moebius b)⁻¹) =
      toIsometryEquiv (b * translationMatrix t * b⁻¹) := fun t => by
    have ht : moebius (translationMatrix t) = translation t := moebius_translation t
    rw [← ht, ← map_inv, ← map_mul, ← map_mul, isometryGroupEquiv_moebius]
  let e : G' ≃* Γ := (MulEquiv.subgroupCongr hΓ.symm).trans (otherGroupEquiv Γ).symm
  have he : ∀ y : G', isometryGroupEquiv (e y).1 = y.1 := fun y =>
    congrArg Subtype.val ((otherGroupEquiv Γ).apply_symm_apply _)
  refine ⟨e.toMonoidHom.comp φ, b, τ₀, e.surjective.comp hsurj, ?_, hperiod, ?_, ?_⟩
  · rw [hτ, ← Complex.ofReal_intCast, Complex.div_ofReal_im]
    exact div_neg_of_neg_of_pos ((hu.contains_eltBall _).im_neg himn) (Int.cast_pos.2 hden)
  · apply isometryGroupEquiv.injective
    rw [htr, ← h1]
    exact (he _).trans (hφ _)
  · apply isometryGroupEquiv.injective
    rw [htr, ← h2]
    refine (he _).trans ?_
    rw [← Subgroup.subtype_apply, ← MonoidHom.comp_apply, D.map_upperProduct]
    simp [hφ]
    rfl

end HolonomyData

end VolumeConjecture.Expansion

end
