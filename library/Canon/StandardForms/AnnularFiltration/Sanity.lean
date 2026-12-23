/-
Tests for the associated graded complex of the annular filtration and for the intersection number
of the directed circles with the arc.
-/
import Canon.StandardForms.AnnularFiltration
import Canon.Khovanov.AnnularComplex.Sanity
import Canon.Diagram.AnnularPresents.Sanity
import Canon.Lemmas.FurtherNotions.AnnularGraded
import Canon.Lemmas.StandardForms.AnnularFiltration.Directions
import Canon.Lemmas.StandardForms.AnnularFiltration.Graded
import Mathlib.Tactic

/-!
# Tests for the annular grading as an intersection number

With the usual signs the grading-preserving part is the sutured differential.  On the closed
braid its associated graded map drops the merge `v₊ ⊗ v₊ ↦ v₊`, which lowers the grading, and
keeps the merges of the mixed labels.  On circles with and without the puncture, nested circles,
the kink and both closed braids the circles can be directed by the labels, and the intersection
number is then the annular grading.  For the round circle about the origin of the plane the sign
agrees with the determinant of the velocities of the ray and of the curve.
-/

namespace StandardForms.AnnularFiltration.Sanity

open Diagram Diagram.Example KhovanovB.AnnularComplexSanity
open KhovanovB hiding mem_annularFiltration_iff differential_mem_annularFiltration

/-! ### The part that keeps the grading -/

/-- Value. The image of a generator: the entries between generators of equal grading. -/
theorem signedAnnularDifferential_single (R : Type) [CommRing R] (A : AnnularPD)
    (σ : A.toPD.State → A.toPD.Crossing → ℤ) (x y : EnhancedState A.toPD) :
    signedAnnularDifferential R A σ (Pi.single x 1) y =
      if kDegree A y = kDegree A x then signedDifferential R A.toPD σ (Pi.single x 1) y else 0 := by
  simp only [signedAnnularDifferential, Matrix.vecMulLinear_apply, Matrix.single_vecMul, one_smul,
    Matrix.row, Matrix.of_apply]

/-- Link. With the usual signs it is the sutured annular differential. -/
theorem signedAnnularDifferential_edgeSign (R : Type) [CommRing R] (A : AnnularPD) :
    signedAnnularDifferential R A edgeSign = annularDifferential R A := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
  show signedAnnularDifferential R A edgeSign (Pi.single x 1) y =
    annularDifferential R A (Pi.single x 1) y
  rw [signedAnnularDifferential_single, annularDifferential, kComponent_single,
    signedDifferential_edgeSign, differential_single, add_zero]
  rfl

/-- Value. With the opposite sign on the one edge of the closed braid a mixed merge has
coefficient `-1`, and the merge of `v₊ ⊗ v₊`, which lowers the grading, is left out although it
occurs in the differential. -/
theorem signedAnnularDifferential_braid :
    signedAnnularDifferential ℤ annularBraid (fun _ _ => -1)
        (Pi.single (braidGen false [1]) 1) (braidGen true [1]) = -1 ∧
      signedAnnularDifferential ℤ annularBraid (fun _ _ => -1)
        (Pi.single (braidGen false []) 1) (braidGen true []) = 0 ∧
      signedDifferential ℤ annularBraid.toPD (fun _ _ => -1)
        (Pi.single (braidGen false []) 1) (braidGen true []) = -1 := by
  simp only [signedAnnularDifferential_single, signedDifferential, Matrix.vecMulLinear_apply,
    Matrix.single_vecMul, one_smul, Matrix.row, Matrix.of_apply, Int.cast_id]
  decide +kernel

/-- Property. With the usual signs it squares to zero. -/
theorem signedAnnularDifferential_sq (R : Type) [CommRing R] (A : AnnularPD) :
    signedAnnularDifferential R A edgeSign * signedAnnularDifferential R A edgeSign = 0 := by
  rw [signedAnnularDifferential_edgeSign]
  exact annularDifferential_sq R A

/-! ### The associated graded complex -/

/-- The class in `F_m / F_(m-1)` of a chain of `F_m`. -/
def classIn (R : Type) [CommRing R] (A : AnnularPD) (m : ℤ) (f : annularFiltration R A m) :
    associatedGraded R A :=
  DirectSum.lof R ℤ _ m (Submodule.Quotient.mk f)

/-- Value. The induced map takes the class of `f` to the class of `d f`. -/
theorem associatedGradedMap_classIn (R : Type) [CommRing R] (A : AnnularPD)
    (d : (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R))
    (hd : ∀ m, ∀ f ∈ annularFiltration R A m, d f ∈ annularFiltration R A m) (m : ℤ)
    (f : annularFiltration R A m) :
    associatedGradedMap R A d hd (classIn R A m f) =
      classIn R A m ⟨d f.1, hd m f.1 f.2⟩ := by
  unfold associatedGradedMap classIn
  rw [DirectSum.lmap_lof]
  rfl

/-- Property. A class vanishes exactly when the chain lies one step lower. -/
theorem classIn_eq_zero_iff (R : Type) [CommRing R] (A : AnnularPD) (m : ℤ)
    (f : annularFiltration R A m) :
    classIn R A m f = 0 ↔ f.1 ∈ annularFiltration R A (m - 1) := by
  rw [classIn, DirectSum.lof_eq_of, ← map_zero (DirectSum.of _ m)]
  refine (DirectSum.of_injective (β := fun m => ↥(annularFiltration R A m) ⧸
    (annularFiltration R A (m - 1)).submoduleOf (annularFiltration R A m)) m).eq_iff.trans ?_
  exact Submodule.Quotient.mk_eq_zero _

/-- The generator `x` as a chain of the term of its grading. -/
def genChain (A : AnnularPD) (x : EnhancedState A.toPD) : annularFiltration ℤ A (kDegree A x) :=
  ⟨Pi.single x 1, (mem_annularFiltration_iff ℤ A _ _).2 fun y hy =>
    Pi.single_eq_of_ne (fun h => lt_irrefl _ (by rwa [h] at hy)) 1⟩

/-- Property. Every element of the `m`-th summand is the class of a chain of `F_m`. -/
theorem exists_classIn_eq_lof (R : Type) [CommRing R] (A : AnnularPD) (m : ℤ)
    (q : ↥(annularFiltration R A m) ⧸
      (annularFiltration R A (m - 1)).submoduleOf (annularFiltration R A m)) :
    ∃ f, classIn R A m f = DirectSum.lof R ℤ (fun m => ↥(annularFiltration R A m) ⧸
      (annularFiltration R A (m - 1)).submoduleOf (annularFiltration R A m)) m q := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨f, rfl⟩

/-- Example. Around the puncture the generator labelled `v₊` has a class that is not zero in the
summand of grading `1` and, as a chain of `F_2`, class zero in that of grading `2`. -/
theorem classIn_core (b : Bool) :
    classIn ℤ (annularCore b) _ (genChain (annularCore b) (coreGen b false)) ≠ 0 ∧
      ∀ h : Pi.single (coreGen b false) (1 : ℤ) ∈ annularFiltration ℤ (annularCore b) 2,
        classIn ℤ (annularCore b) 2 ⟨_, h⟩ = 0 := by
  have hk := (kDegree_core b).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [classIn_eq_zero_iff, mem_annularFiltration_iff] at h
    have := h (coreGen b false) (by omega)
    simp [genChain] at this
  · rw [classIn_eq_zero_iff, mem_annularFiltration_iff]
    intro x hx
    exact Pi.single_eq_of_ne (fun e => by subst e; omega) 1

/-- Property. With one generator and coefficients in the field with two elements the associated
graded module is one line: it has at most two elements, the chains having two. -/
theorem associatedGraded_two_of_subsingleton (A : AnnularPD) :
    Subsingleton (EnhancedState A.toPD) →
      ∀ a b c : associatedGraded (ZMod 2) A, a = b ∨ a = c ∨ b = c := by
  intro _ a b c
  by_cases hne : Nonempty (EnhancedState A.toPD)
  swap
  · left
    refine DFinsupp.ext fun m => ?_
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (a m)
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (b m)
    rw [← hf, ← hg, Submodule.Quotient.eq]
    exact (mem_annularFiltration_iff (ZMod 2) A _ _).2 fun x => (hne ⟨x⟩).elim
  obtain ⟨x₀⟩ := hne
  have key : ∀ u v : associatedGraded (ZMod 2) A,
      ∀ (f g : annularFiltration (ZMod 2) A (kDegree A x₀)),
      Submodule.Quotient.mk f = u (kDegree A x₀) → Submodule.Quotient.mk g = v (kDegree A x₀) →
        f.1 x₀ = g.1 x₀ → u = v := by
    intro u v f g hf hg hfg
    refine DFinsupp.ext fun m => ?_
    by_cases hm : m = kDegree A x₀
    · subst hm
      rw [← hf, ← hg, Submodule.Quotient.eq]
      refine (mem_annularFiltration_iff (ZMod 2) A _ _).2 fun x _ => ?_
      rw [Subsingleton.elim x x₀]
      exact sub_eq_zero.2 hfg
    · obtain ⟨f', hf'⟩ := Submodule.Quotient.mk_surjective _ (u m)
      obtain ⟨g', hg'⟩ := Submodule.Quotient.mk_surjective _ (v m)
      rw [← hf', ← hg', Submodule.Quotient.eq]
      refine (mem_annularFiltration_iff (ZMod 2) A _ _).2 fun x hx => ?_
      rw [Subsingleton.elim x x₀] at hx ⊢
      exact sub_eq_zero.2 (((mem_annularFiltration_iff _ _ _ _).1 f'.2 x₀ (by omega)).trans
        ((mem_annularFiltration_iff _ _ _ _).1 g'.2 x₀ (by omega)).symm)
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (a (kDegree A x₀))
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (b (kDegree A x₀))
  obtain ⟨h, hh⟩ := Submodule.Quotient.mk_surjective _ (c (kDegree A x₀))
  have two : ∀ p q r : ZMod 2, p = q ∨ p = r ∨ q = r := by decide
  rcases two (f.1 x₀) (g.1 x₀) (h.1 x₀) with e | e | e
  · exact Or.inl (key a b f g hf hg e)
  · exact Or.inr (Or.inl (key a c f h hf hh e))
  · exact Or.inr (Or.inr (key b c g h hg hh e))

/-- Property. The identity induces the identity. -/
theorem associatedGradedMap_id (R : Type) [CommRing R] (A : AnnularPD)
    (h : ∀ m, ∀ f ∈ annularFiltration R A m, LinearMap.id (R := R) f ∈ annularFiltration R A m) :
    associatedGradedMap R A LinearMap.id h = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun m => ?_
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H f => exact associatedGradedMap_classIn R A LinearMap.id h m f

/-- Property. The map induced by a composite is the composite of the induced maps. -/
theorem associatedGradedMap_comp (R : Type) [CommRing R] (A : AnnularPD)
    (d e : (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R))
    (hd : ∀ m, ∀ f ∈ annularFiltration R A m, d f ∈ annularFiltration R A m)
    (he : ∀ m, ∀ f ∈ annularFiltration R A m, e f ∈ annularFiltration R A m) :
    associatedGradedMap R A (d ∘ₗ e) (fun m f hf => hd m _ (he m f hf)) =
      associatedGradedMap R A d hd ∘ₗ associatedGradedMap R A e he :=
  FurtherNotions.associatedGradedMap_comp hd he

/-- Link. The chains are the associated graded module, a generator of grading `m` being its class in
`F_m / F_(m-1)`, and the map induced by the Khovanov differential with any signs, which carries
every term of the filtration into itself, is then its part that keeps the grading. -/
theorem exists_equiv_associatedGraded (R : Type) [CommRing R] (A : AnnularPD)
    (σ : A.toPD.State → A.toPD.Crossing → ℤ) :
    ∃ (hd : ∀ m, ∀ f ∈ annularFiltration R A m,
        signedDifferential R A.toPD σ f ∈ annularFiltration R A m)
      (e : (EnhancedState A.toPD → R) ≃ₗ[R] associatedGraded R A),
      (∀ (x : EnhancedState A.toPD) (h : Pi.single x 1 ∈ annularFiltration R A (kDegree A x)),
        e (Pi.single x 1) = classIn R A (kDegree A x) ⟨Pi.single x 1, h⟩) ∧
      ∀ f, associatedGradedMap R A (signedDifferential R A.toPD σ) hd (e f) =
        e (signedAnnularDifferential R A σ f) := by
  have hF : ∀ (p : ℤ) (f : EnhancedState A.toPD → R),
      f ∈ annularFiltration R A p ↔ ∀ x, f x ≠ 0 → kDegree A x ≤ p := fun p f =>
    KhovanovB.mem_annularFiltration_iff A
  have hs : ∀ x : EnhancedState A.toPD,
      Cancellation.SupportedIn (kDegree A) (kDegree A x) (Pi.single x (1 : R)) := fun x y hy => by
    rw [Pi.single_apply] at hy
    split_ifs at hy with h
    exacts [congrArg _ h, absurd rfl hy]
  have hm : mainPart (kDegree A) (signedDifferential R A.toPD σ) =
      signedAnnularDifferential R A σ := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
    show mainPart (kDegree A) (signedDifferential R A.toPD σ) (Pi.single x 1) y =
      signedAnnularDifferential R A σ (Pi.single x 1) y
    rw [mainPart_of_supportedIn (hs x), Cancellation.restrictTo_apply,
      signedAnnularDifferential_single]
  refine ⟨signedDifferential_mem R A σ, gradedEquiv hF,
    fun x _ => gradedEquiv_of_supportedIn hF (hs x), fun f => DFinsupp.ext fun m => ?_⟩
  rw [← hm, gradedEquiv_mainPart hF (signedDifferential_mem R A σ)]
  rfl

/-- Example. On the closed braid the Khovanov differential, which carries every term of the
filtration into itself, sends `v₊ ⊗ v₊` to a non-zero chain, whose class in the quotient of grading
`2` is zero; that of `v₊ ⊗ v₋` is not killed. -/
theorem associatedGradedMap_braid :
    ∃ hd : ∀ m, ∀ f ∈ annularFiltration ℤ annularBraid m,
      differential ℤ annularBraid.toPD f ∈ annularFiltration ℤ annularBraid m,
    associatedGradedMap ℤ annularBraid (differential ℤ annularBraid.toPD) hd
        (classIn ℤ annularBraid _ (genChain annularBraid (braidGen false []))) = 0 ∧
      differential ℤ annularBraid.toPD (Pi.single (braidGen false []) 1) ≠ 0 ∧
      associatedGradedMap ℤ annularBraid (differential ℤ annularBraid.toPD) hd
        (classIn ℤ annularBraid _ (genChain annularBraid (braidGen false [1]))) ≠ 0 := by
  refine ⟨fun m f hf => differential_mem_annularFiltration ℤ annularBraid m f hf, ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [associatedGradedMap_classIn, classIn_eq_zero_iff, mem_annularFiltration_iff]
    intro y
    simp only [genChain, differential_single, Int.cast_id]
    revert y
    decide
  · have := congrFun h (braidGen true [])
    rw [differential_single] at this
    revert this
    decide
  · rw [associatedGradedMap_classIn, classIn_eq_zero_iff, mem_annularFiltration_iff] at h
    have := h (braidGen true [1]) (by decide)
    simp only [genChain, differential_single, Int.cast_id] at this
    revert this
    decide

/-! ### Directions and intersection numbers -/

/-- The sides being finitely many, it is decidable whether they are those that face `O`. -/
local instance instDecidableFacesInfinity (A : AnnularPD) (E : A.toPD.Side → Bool) :
    Decidable (FacesInfinity A E) := by
  unfold FacesInfinity
  infer_instance

/-- Being directed as the labels say is decidable, the sides being finitely many. -/
local instance instDecidableIsLabelOrientation (A : AnnularPD) (x : EnhancedState A.toPD)
    (r : A.toPD.Side → Bool) : Decidable (IsLabelOrientation A x r) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ _
    (@Fintype.decidableForallFintype _ _ (fun _ =>
      @Fintype.decidableExistsFintype _ _ (fun _ => inferInstance) _) _)) _

/-- Example. On two circles around the puncture with a trivial one between them every generator has
directions as its labels say, and for all of them the intersection number is the annular grading. -/
theorem intersectionNumber_eq_kDegree_three :
    ∀ x : EnhancedState annularThree.toPD, (∃ r, IsLabelOrientation _ x r) ∧
      ∀ r, IsLabelOrientation _ x r → intersectionNumber _ r = kDegree _ x :=
  fun x => ⟨exists_isLabelOrientation x, fun _ hr => intersectionNumber_eq_kDegree hr⟩

/-- Example. On a circle beside the puncture that the arc crosses twice every generator has
directions as its labels say, and for all of them the intersection number is the annular grading. -/
theorem intersectionNumber_eq_kDegree_small :
    ∀ x : EnhancedState annularSmallCrossed.toPD, (∃ r, IsLabelOrientation _ x r) ∧
      ∀ r, IsLabelOrientation _ x r → intersectionNumber _ r = kDegree _ x := by
  decide +kernel

/-- Example. On the kink around the puncture every generator has directions as its labels say, and
for all of them the intersection number is the annular grading. -/
theorem intersectionNumber_eq_kDegree_kink :
    ∀ x : EnhancedState annularKink.toPD, (∃ r, IsLabelOrientation _ x r) ∧
      ∀ r, IsLabelOrientation _ x r → intersectionNumber _ r = kDegree _ x := by
  decide +kernel

/-- Example. On the closed positive braid every generator has directions as its labels say, and for
all of them the intersection number is the annular grading. -/
theorem intersectionNumber_eq_kDegree_braid :
    ∀ x : EnhancedState annularBraid.toPD, (∃ r, IsLabelOrientation _ x r) ∧
      ∀ r, IsLabelOrientation _ x r → intersectionNumber _ r = kDegree _ x := by
  decide +kernel

/-- Example. On the closed negative braid every generator has directions as its labels say, and for
all of them the intersection number is the annular grading. -/
theorem intersectionNumber_eq_kDegree_braidNeg :
    ∀ x : EnhancedState annularBraidNeg.toPD, (∃ r, IsLabelOrientation _ x r) ∧
      ∀ r, IsLabelOrientation _ x r → intersectionNumber _ r = kDegree _ x := by
  decide +kernel

/-- Value. Around the puncture the circle labelled `v₊` has its left, the side of `X`, on the
side from which the arc arrives: it counts `1`; labelled `v₋`, it counts `-1`. -/
theorem intersectionNumber_core (b : Bool) :
    IsLabelOrientation (annularCore b) (coreGen b false) (Sum.elim (fun d => d.1.elim0)
        fun p => p.2 != b) ∧
      intersectionNumber (annularCore b) (Sum.elim (fun d => d.1.elim0) fun p => p.2 != b) = 1 ∧
      IsLabelOrientation (annularCore b) (coreGen b true) (Sum.elim (fun d => d.1.elim0)
        fun p => p.2 == b) ∧
      intersectionNumber (annularCore b) (Sum.elim (fun d => d.1.elim0) fun p => p.2 == b) =
        -1 := by
  revert b
  decide +kernel

/-- Value. A circle beside the puncture that the arc enters at the side `true` and leaves: with
the label `v₊` the inside, the side `false`, is on the left, so the two meetings count `-1` and
`1`. -/
theorem isLabelOrientation_smallCrossed :
    IsLabelOrientation annularSmallCrossed ⟨fun c => c.elim0, fun _ => false⟩
        (Sum.elim (fun d => d.1.elim0) Prod.snd) ∧
      intersectionNumber annularSmallCrossed (Sum.elim (fun d => d.1.elim0) Prod.snd) = 0 ∧
      ¬ IsLabelOrientation annularSmallCrossed ⟨fun c => c.elim0, fun _ => true⟩
        (Sum.elim (fun d => d.1.elim0) Prod.snd) := by
  decide +kernel

/-- The code of one round loop without crossings. -/
def roundLoop : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩

/-- The round loop around the puncture, met once by the arc. -/
def roundAround : AnnularPD := ⟨roundLoop, [Sum.inr ((0 : Fin 1), true)], by decide⟩

/-- The round loop beside the puncture, met twice by the arc. -/
def roundBeside : AnnularPD :=
  ⟨roundLoop, [Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), false)], by decide⟩

/-- The closure of the two-strand braid with one crossing, the puncture in one lobe. -/
def closedBraid : AnnularPD :=
  ⟨⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩,
    [Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (2 : ZMod 4))], by decide⟩

/-- Value. Met once, the round circle counts `1` labelled `v₊` and `-1` labelled `v₋`, however it
is directed by the label. -/
theorem intersectionNumber_roundAround :
    ∀ v : Bool, ∀ r,
      IsLabelOrientation roundAround ⟨fun c => c.elim0, fun _ => v⟩ r →
        intersectionNumber roundAround r = if v then -1 else 1 := by
  decide +kernel

/-- Value. On the round circle beside the puncture the label `v₊` puts the first side met on the
right, and the label `v₋` does not. -/
theorem isLabelOrientation_roundBeside :
    IsLabelOrientation roundBeside ⟨fun c => c.elim0, fun _ => false⟩
        (Sum.elim (fun d => d.1.elim0) Prod.snd) ∧
      ¬ IsLabelOrientation roundBeside ⟨fun c => c.elim0, fun _ => true⟩
        (Sum.elim (fun d => d.1.elim0) Prod.snd) := by
  decide +kernel

/-- A circle with a kink, the puncture in one of its two lobes and the point `O` outside. -/
def kinkAround : AnnularPD :=
  ⟨⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩,
    [Sum.inl ((0 : Fin 1), (1 : ZMod 4))], by decide⟩

/-- Value. Smoothing the kink gives a circle around the puncture, labelled `u`, and a small one
beside it that the arc misses, labelled `v`. Each of them is directed by its label, in one way only:
with the label `v₊` the inside is on the left. -/
theorem isLabelOrientation_kinkAround :
    ∀ u v : Bool, ∀ r, IsLabelOrientation kinkAround
        ⟨fun _ => false, fun C => if C = kinkAround.meetingCircle _ (0 : Fin 1) then u else v⟩ r ↔
      r (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) = !u ∧ r (Sum.inl ((0 : Fin 1), (1 : ZMod 4))) = u ∧
        r (Sum.inl ((0 : Fin 1), (2 : ZMod 4))) = !v ∧
          r (Sum.inl ((0 : Fin 1), (3 : ZMod 4))) = v := by
  decide +kernel

/-- Value. On the closed braid every generator can be directed by its labels, and the intersection
number is then the grading. -/
theorem intersectionNumber_closedBraid :
    ∀ x : EnhancedState closedBraid.toPD, (∃ r, IsLabelOrientation _ x r) ∧
      ∀ r, IsLabelOrientation _ x r → intersectionNumber _ r = kDegree _ x := by
  decide +kernel

/-- Value. On the closed braid the merge `v₊ ⊗ v₊ ↦ v₊` occurs in the differential and is left out
of the part that keeps the grading. -/
theorem signedAnnularDifferential_closedBraid :
    signedAnnularDifferential ℤ closedBraid (fun _ _ => 1)
        (Pi.single ⟨fun _ => false, fun _ => false⟩ 1) ⟨fun _ => true, fun _ => false⟩ = 0 ∧
      signedDifferential ℤ closedBraid.toPD (fun _ _ => 1)
        (Pi.single ⟨fun _ => false, fun _ => false⟩ 1) ⟨fun _ => true, fun _ => false⟩ = 1 := by
  simp only [signedAnnularDifferential_single, signedDifferential, Matrix.vecMulLinear_apply,
    Matrix.single_vecMul, one_smul, Matrix.row, Matrix.of_apply, Int.cast_id]
  decide +kernel

/-- Property. If the arc meets every connected piece of the diagram, the labels direct the circles
in one way only. -/
theorem isLabelOrientation_unique (A : AnnularPD) (x : EnhancedState A.toPD)
    (hA : ∀ a, ∃ i, A.toPD.SamePiece a (A.gamma.get i)) (r r' : A.toPD.Side → Bool)
    (h : IsLabelOrientation A x r) (h' : IsLabelOrientation A x r') : r = r' :=
  eq_of_isLabelOrientation hA h h'

/-- Property. Of the two sides of an arc just one is on the right of its circle. -/
theorem isLabelOrientation_otherSide (A : AnnularPD) (x : EnhancedState A.toPD)
    (r : A.toPD.Side → Bool) (h : IsLabelOrientation A x r) (a : A.toPD.Side) :
    r (A.toPD.otherSide a) = !r a :=
  h.apply_otherSide a

/-- Property. The direction runs on through a smoothed crossing: if the circle arrives there along
one arc, it leaves along the arc joined to it. -/
theorem isLabelOrientation_smooth (A : AnnularPD) (x : EnhancedState A.toPD)
    (r : A.toPD.Side → Bool) (h : IsLabelOrientation A x r) (d : A.toPD.Dart) :
    r (Sum.inl (A.toPD.smooth x.state d)) = !r (Sum.inl d) :=
  h.apply_smooth d

/-- Property. At its last meeting with a circle the arc comes from the left if the label is `v₊`
and from the right if it is `v₋`. -/
theorem isLabelOrientation_last (A : AnnularPD) (x : EnhancedState A.toPD)
    (r : A.toPD.Side → Bool) (h : IsLabelOrientation A x r) (i : Fin A.gamma.length)
    (hi : ∀ j, i < j → A.meetingCircle x.state j ≠ A.meetingCircle x.state i) :
    r (A.gamma.get i) = x.label (A.meetingCircle x.state i) :=
  h.apply_gamma hi

/-- Non-example. A function constant on the sides directs nothing: no arc has both sides on the
right. -/
theorem not_isLabelOrientation_const (A : AnnularPD) (x : EnhancedState A.toPD) (v : Bool)
    (a : A.toPD.Side) : ¬ IsLabelOrientation A x fun _ => v := fun h =>
  Bool.not_ne_self v (isLabelOrientation_otherSide A x _ h a).symm

/-- Non-example. A direction that runs against itself at a smoothed crossing is refused: a function
that agrees on two sides joined there directs nothing. -/
theorem not_isLabelOrientation_of_smooth (A : AnnularPD) (x : EnhancedState A.toPD)
    (r : A.toPD.Side → Bool) (d : A.toPD.Dart)
    (h : r (Sum.inl (A.toPD.smooth x.state d)) = r (Sum.inl d)) : ¬ IsLabelOrientation A x r :=
  fun h' => Bool.not_ne_self _ ((isLabelOrientation_smooth A x r h' d).symm.trans h)

/-- Property. The label of a met circle fixes the direction: reversing all circles does not give
the directions of the same labels. -/
theorem not_isLabelOrientation_reverse (A : AnnularPD) (x : EnhancedState A.toPD)
    (r : A.toPD.Side → Bool) (h : IsLabelOrientation A x r) (hγ : A.gamma ≠ []) :
    ¬ IsLabelOrientation A x fun a => !r a := by
  intro h'
  have hpos : 0 < A.gamma.length := List.length_pos_of_ne_nil hγ
  let i : Fin A.gamma.length := ⟨A.gamma.length - 1, by omega⟩
  have hi : ∀ j, i < j → A.meetingCircle x.state j ≠ A.meetingCircle x.state i := by
    intro j hj
    have h1 : A.gamma.length - 1 < j.1 := hj
    omega
  exact Bool.not_ne_self _ ((isLabelOrientation_last A x _ h' i hi).trans
    (isLabelOrientation_last A x r h i hi).symm)

/-- Property. Reversing all circles changes the sign of the intersection number. -/
theorem intersectionNumber_reverse (A : AnnularPD) (r : A.toPD.Side → Bool) :
    intersectionNumber A (fun a => !r a) = -intersectionNumber A r := by
  unfold intersectionNumber
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : r (A.gamma.get i) = true
  · simp [List.get_eq_getElem] at h ⊢
    simp [h]
  · simp [List.get_eq_getElem] at h ⊢
    simp [h]

/-- Property. A meeting from the right counts `-1`, one from the left `1`: with no meeting from
the right the number is the number of meetings. -/
theorem intersectionNumber_of_left (A : AnnularPD) (r : A.toPD.Side → Bool)
    (h : ∀ i, r (A.gamma.get i) = false) : intersectionNumber A r = A.gamma.length := by
  simp only [intersectionNumber, h]
  simp

/-- Property. The intersection number is at most the number of meetings in absolute value. -/
theorem abs_intersectionNumber_le (A : AnnularPD) (r : A.toPD.Side → Bool) :
    |intersectionNumber A r| ≤ A.gamma.length := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [apply_ite]

/-- Value. A path that meets two circles around the puncture three times each: outwards through
both, back, and out again. With both labelled `v₊` the six meetings count `2` in all. -/
theorem intersectionNumber_wandering :
    let A : AnnularPD :=
      ⟨unlink 2, [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
        Sum.inr ((1 : Fin 2), false), Sum.inr ((0 : Fin 2), false), Sum.inr ((0 : Fin 2), true),
        Sum.inr ((1 : Fin 2), true)], by decide⟩
    let r : A.toPD.Side → Bool := Sum.elim (fun d => d.1.elim0) fun p => !p.2
    IsLabelOrientation A ⟨fun c => c.elim0, fun _ => false⟩ r ∧
      intersectionNumber A r = 2 ∧ kDegree A ⟨fun c => c.elim0, fun _ => false⟩ = 2 := by
  decide +kernel

/-- Link. For the round circle about the origin, run counterclockwise, with the code
`annularCore true` read off the ray from the origin: the code's directions for the label `v₊`
count `1`, and the velocity of the ray followed by that of the circle is a positive pair. -/
theorem intersectionNumber_circlePlane (i : Fin 1) (t : ℝ) :
    (annularCore true).Presents (AnnularPresentsSanity.coreOrientation true)
        AnnularPresentsSanity.circlePlane ∧
      IsLabelOrientation (annularCore true) (coreGen true false)
        (Sum.elim (fun d => d.1.elim0) fun p => p.2 != true) ∧
      intersectionNumber (annularCore true)
        (Sum.elim (fun d => d.1.elim0) fun p => p.2 != true) = 1 ∧
      0 < planeDet (AnnularPresentsSanity.circlePlane i t)
        (deriv (AnnularPresentsSanity.circlePlane i) t) := by
  refine ⟨AnnularPresentsSanity.presents_core, (intersectionNumber_core true).1,
    (intersectionNumber_core true).2.1, ?_⟩
  have h := AnnularPresentsSanity.planeDet_circlePlane i t
  simp only [planeDet] at h ⊢
  linarith

end StandardForms.AnnularFiltration.Sanity
