/-
Tests of symplectic Khovanov cohomology.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer.Sanity
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.GradingShift
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Cohomology
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.RingCohomology
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.MarkovMoves
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedMarkovMoves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Assembly
import Canon.SymplecticKhovanov.Invariant
import Canon.SymplecticKhovanov.Invariant.Data.Sanity

/-!
# Tests of symplectic Khovanov cohomology

* The unknot, as the closure of one strand and of a generator or its inverse on two strands: for all
  data the group is `ℤ/2` in the degrees `-1` and `1`, and with orientations, over every ring, the
  ring in these degrees.
* All braid words: over a field of characteristic zero the group is the Khovanov homology of the
  closure, with its two gradings made one.
* The trefoil: for all data over such a field the dimensions are one, two and one in the degrees
  `-1`, `-3` and `-6`.
* An unlinked unknot: over such a field a strand without crossings tensors the cohomology with that
  of the unknot.
* The Euler characteristic, over every field, is a power of `-2` with the number of components as
  exponent.  So the cohomology of no braid vanishes.
* No strands: every choice of data gives the coefficient ring in degree zero alone.
* All braids: there are data, with the cohomology just named for the trivial braid on one strand
  and for the trefoil, and all data have the same cohomology, over the field with two elements and
  over every commutative ring.  The Markov moves do not change it.
* All data on any number of strands: there are orientations, the cohomology over a ring does not
  depend on them, modulo two it is that without signs, and it satisfies the universal coefficient
  theorem.
-/

noncomputable section

namespace SymplecticKhovanov.InvariantTest

open Set EmbeddedKahler Braid HeegaardFloer SeidelSmith Models KhovanovStudies.SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov (isSpherePower_of_isNested simplyConnected_of_isSpherePower
  strictMono_symmetricPoints sum_symmetricPoints)

attribute [local instance] subsingleton_slice_zero

/-! ### All data -/

/-- Every braid has data. -/
theorem nonempty_data {n : ℕ} (β : BraidGroup n) : Nonempty (InvariantData n β) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have := BraidGroup.subsingleton_of_le_one (n := 0) zero_le_one
    obtain rfl := Subsingleton.elim β 1
    exact nonempty_invariantData_empty
  · exact (exists_invariantData hn (strictMono_symmetricPoints n) (sum_symmetricPoints n)
      β).nonempty

/-- **The data do not matter:** all data of a braid have the same cohomology, over the field with
two elements and, for all orientations, over every commutative ring. -/
theorem cohomology_data {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n} (D D' : InvariantData n β) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) ∧ ∀ (R : Type) [CommRing R]
      (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
      (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet),
        Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) :=
  ⟨InvariantData.nonempty_cohomology_equiv hn D D' k, fun R _ o o' =>
    InvariantData.nonempty_cohomologyOver_equiv hn R D D' o o' k⟩

/-- **The Markov moves:** over every commutative ring the cohomology stays the same when the braid
is conjugated with a generator, and when a strand and a crossing of either sign are added. -/
theorem cohomologyOver_markovMoves {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n} (D : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (R : Type) [CommRing R]
    (k : ℤ) :
    (∀ (i : Fin (n - 1)) (D' : InvariantData n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i))
      (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet),
        Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k)) ∧
      ∀ (b : Bool) (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
          BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨n - 1, by omega⟩, b)])))
        (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet),
          Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) :=
  ⟨fun i D' o' => D.nonempty_cohomologyOver_equiv_conj hn R i D' o o' k, fun b D' o' =>
    D.nonempty_cohomologyOver_equiv_stabilise R b ⟨n - 1, by omega⟩ (Nat.sub_add_cancel hn) D' o o'
      k⟩

/-- Both Lagrangians of all data are products of `n` two-spheres. -/
theorem isSpherePower_lagrangians {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) :
    IsSpherePower n D.lagrangian ∧
      IsSpherePower n ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) := by
  have h := isSpherePower_of_isNested D.isNestedMatchingLagrangian
  refine ⟨h, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [lagrangian_empty] at h ⊢
    rwa [image_univ, (Function.surjective_to_subsingleton _).range_eq]
  · exact isSpherePower_image hn D

/-- **Orientations do not matter:** all data have coherent orientations, and for all of them the
cohomology over a ring is the same. -/
theorem cohomologyOver_orientations {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) :
    Nonempty (CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) ∧
      ∀ (R : Type) [CommRing R]
        (o o' : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ),
          Nonempty (D.cohomologyOver R o k ≃ₗ[R] D.cohomologyOver R o' k) := by
  obtain ⟨h₀, h₁⟩ := isSpherePower_lagrangians D
  have h := SignedFloerSanity.cohomologyOver_spheres (D := D.floer) h₀ h₁
  exact ⟨h.1, fun R _ o o' k => h.2 R o o' (floerDegree β k)⟩

/-- Modulo two the cohomology with signs is that without. -/
theorem cohomologyOver_zmod_two {n : ℕ} {β : BraidGroup n} (D : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver (ZMod 2) o k ≃ₗ[ZMod 2] D.cohomology k) :=
  SignedFloerSanity.cohomologyOver_zmod_two D.floer o (floerDegree β k)

/-- **Universal coefficients**: the cohomology modulo `m` consists of that over the integers modulo
`m` and of the elements of the next degree that `m` kills. -/
theorem cohomologyOver_universalCoefficients {n : ℕ} {β : BraidGroup n} (D : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) {m : ℕ} (hm : m ≠ 0)
    (k : ℤ) :
    ∃ (ρ : D.cohomologyOver ℤ o k →+ D.cohomologyOver (ZMod m) o k)
      (γ : D.cohomologyOver (ZMod m) o k →+ D.cohomologyOver ℤ o (k + 1)),
      Function.Exact (fun x : D.cohomologyOver ℤ o k => (m : ℤ) • x) ρ ∧ Function.Exact ρ γ ∧
        Function.Exact γ fun x : D.cohomologyOver ℤ o (k + 1) => (m : ℤ) • x := by
  obtain ⟨h₀, h₁⟩ := isSpherePower_lagrangians D
  have h := SignedFloerSanity.cohomologyOver_universalCoefficients h₀ h₁ o hm (floerDegree β k)
  rwa [← floerDegree_add] at h

/-- **The grading does not matter:** every other grading of the Lagrangian is on it that of data
with the same Lagrangian and the same cohomology, over the field with two elements and over
rings. -/
theorem exists_data_of_isGrading {n : ℕ} {β : BraidGroup n} (D : InvariantData n β)
    {θ : Slice n → ℝ} (h : IsGrading (fibreVolume n) D.lagrangian θ) :
    ∃ D' : InvariantData n β, D'.lagrangian = D.lagrangian ∧ EqOn D'.grading θ D.lagrangian ∧
      (∀ k, Nonempty (D'.cohomology k ≃ₗ[ZMod 2] D.cohomology k)) ∧
      ∀ (R : Type) [CommRing R]
        (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet),
        ∃ o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet,
          ∀ k, Nonempty (D'.cohomologyOver R o' k ≃ₗ[R] D.cohomologyOver R o k) := by
  have hc : IsPreconnected D.lagrangian := by
    have := (simplyConnected_of_isSpherePower
      (isSpherePower_lagrangians D).1).1
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ y ∈ D.lagrangian, θ y = D.grading y + m := by
    rcases D.lagrangian.eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
    · exact ⟨0, fun y hy => absurd hy (by simp [he])⟩
    have hZ := (GradingTest.isGrading_shift_iff _ D.isGrading).2 h
    obtain ⟨m, hm⟩ := hZ y₀ hy₀
    refine ⟨m, fun y hy => ?_⟩
    have e := eq_of_integer_valued (f := id) (hc.image _ (h.1.sub D.isGrading.1)) continuousOn_id
      (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨p, hp⟩ := hZ z hz
        exact ⟨p, by simp [hp]⟩)
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hy₀)
    simp [hm] at e
    linarith
  exact ⟨shiftData D m, rfl, fun y hy => (hm y hy).symm,
    fun k => cohomology_shiftData D m k,
    fun R _ o => ⟨shiftDataOrientations D m o, fun k =>
      cohomologyOver_shiftData D m k R o⟩⟩

/-! ### The unknot -/

/-- One strand shifts the degree by one. -/
theorem floerDegree_one (β : BraidGroup 1) (k : ℤ) : floerDegree β k = k + 1 := by
  have := BraidGroup.subsingleton_of_le_one (n := 1) le_rfl
  obtain rfl := Subsingleton.elim β 1
  simp [floerDegree]

/-- **The unknot on one strand:** for all data and orientations the cohomology over a ring is the
ring in the degrees `-1` and `1` and vanishes in the others. -/
theorem cohomologyOver_one_strand {β : BraidGroup 1} (D : InvariantData 1 β) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    (k = -1 ∨ k = 1 → Nonempty (D.cohomologyOver R o k ≃ₗ[R] R)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (D.cohomologyOver R o k)) := by
  have h := floer_cohomologyOver_one D R o (floerDegree β k)
  have hk := floerDegree_one β k
  exact ⟨fun h1 => h.1 (by omega), fun h1 h2 => h.2 (by omega) (by omega)⟩

/-- Over the field with two elements it is `ℤ/2` in these degrees. -/
theorem cohomology_one_strand {β : BraidGroup 1} (D : InvariantData 1 β) (k : ℤ) :
    (k = -1 ∨ k = 1 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (D.cohomology k)) := by
  have h := floer_cohomology_one D (floerDegree β k)
  have hk := floerDegree_one β k
  exact ⟨fun h1 => h.1 (by omega), fun h1 h2 => h.2 (by omega) (by omega)⟩

/-- **The unknot on two strands,** as the closure of the generator and of its inverse: all data and
orientations give the same groups as on one strand. -/
theorem cohomologyOver_generator {β : BraidGroup 2}
    (hβ : β = BraidGroup.σ 0 ∨ β = (BraidGroup.σ 0)⁻¹) (D : InvariantData 2 β) (R : Type)
    [CommRing R] (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    (k = -1 ∨ k = 1 → Nonempty (D.cohomologyOver R o k ≃ₗ[R] R)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (D.cohomologyOver R o k)) := by
  obtain ⟨b, hb, rfl⟩ : ∃ b : Bool, floerDegree β k = k + 1 + (if b then 2 else 0) ∧
      β = BraidGroup.mk 2 (FreeGroup.mk [(0, b)]) := by
    rcases hβ with rfl | rfl
    exacts [⟨true, by simp [floerDegree, BraidGroup.exponentSum]; ring, rfl⟩,
      ⟨false, by simp [floerDegree, BraidGroup.exponentSum]; ring, rfl⟩]
  have h := floer_cohomologyOver_generator D R o rfl (k + 1 + if b then 2 else 0)
  rw [← hb] at h
  exact ⟨fun h1 => h.1 (by omega), fun h1 h2 => h.2 (by omega) (by omega)⟩

/-- The same over the field with two elements. -/
theorem cohomology_generator {β : BraidGroup 2}
    (hβ : β = BraidGroup.σ 0 ∨ β = (BraidGroup.σ 0)⁻¹) (D : InvariantData 2 β) (k : ℤ) :
    (k = -1 ∨ k = 1 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (D.cohomology k)) := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  obtain ⟨e⟩ := cohomologyOver_zmod_two D o k
  have h := cohomologyOver_generator hβ D (ZMod 2) o k
  exact ⟨fun h1 => (h.1 h1).map e.symm.trans, fun h1 h2 =>
    have := h.2 h1 h2
    e.symm.injective.subsingleton⟩

/-! ### Khovanov homology and the trefoil -/

open Diagram KhovanovB KhovanovB.HomologySanity
open scoped DirectSum

/-- **Khovanov homology:** over a field of characteristic zero all data of a braid word, with all
orientations, have the Khovanov homology of its closure, collected in the bidegrees `(i, i - k)`. -/
theorem cohomologyOver_closure {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) (F : Type)
    [Field F] [CharZero F] (D : InvariantData n (BraidGroup.mk n (FreeGroup.mk w)))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver F o k ≃ₗ[F]
      ⨁ i : ℤ, KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) :=
  nonempty_cohomologyOver_equiv_of_word hn w D o k

/-- Over a field in which two is not zero the Khovanov homology of the trefoil has dimension one in
four bidegrees and vanishes in the others. -/
theorem finrank_homology_trefoil (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (i j : ℤ) :
    Module.Finite F (KhovanovB.homology F BasicSanity.trefoil trefoilOrientation i j) ∧
      Module.finrank F (KhovanovB.homology F BasicSanity.trefoil trefoilOrientation i j) =
        if (i, j) ∈ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9)] then 1 else 0 := by
  split_ifs with h
  · suffices h : Nonempty (KhovanovB.homology F BasicSanity.trefoil trefoilOrientation i j ≃ₗ[F] F)
      from h.elim fun e => ⟨.equiv e.symm, e.finrank_eq.trans (Module.finrank_self F)⟩
    obtain ⟨e1, e2, e3, e4⟩ := homology_trefoil F
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [e1, e2, e3, e4]
  · suffices h : Subsingleton (KhovanovB.homology F BasicSanity.trefoil trefoilOrientation i j) from
      ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
    by_cases h' : (i, j) = (3, 7)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      obtain ⟨e⟩ := homology_trefoil_three_seven F
      have : Subsingleton (F ⧸ Ideal.span {((2 : ℤ) : F)}) := by
        rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
        simpa using h2
      exact e.injective.subsingleton
    · exact homology_trefoil_eq_zero F (fun x hx => (mul_eq_zero.1 hx).resolve_left h2) i j
        (by simp_all)

/-- **The trefoil,** as the closure of three equal crossings on two strands: over a field of
characteristic zero the cohomology has the dimensions one, two and one in the degrees `-1`, `-3` and
`-6` and vanishes in the others. -/
theorem finrank_cohomologyOver_trefoil (F : Type) [Field F] [CharZero F]
    (D : InvariantData 2 (BraidGroup.σ 0 ^ 3))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    Module.Finite F (D.cohomologyOver F o k) ∧ Module.finrank F (D.cohomologyOver F o k) =
      if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0 := by
  let w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]
  have key : ∀ β, BraidGroup.mk 2 (FreeGroup.mk w) = β → ∀ (D : InvariantData 2 β)
      (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet),
      Module.Finite F (D.cohomologyOver F o k) ∧ Module.finrank F (D.cohomologyOver F o k) =
        if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0 := by
    rintro _ rfl D o
    obtain ⟨e⟩ := cohomologyOver_closure one_le_two w F D o k
    have f (i : ℤ) := (homology_isoCarrying_diagram F BasicSanity.trefoil (closureDiagram w)
      trefoilOrientation (closureOrientation w) (by decide +kernel) i (i - k)).some
    have h (i : ℤ) := finrank_homology_trefoil F two_ne_zero i (i - k)
    have (i : ℤ) := (h i).1
    have (i : ℤ) := Module.Finite.equiv (f i).symm
    have h0 : ∀ i ∉ ({0, 2, 3} : Finset ℤ), Subsingleton
        (KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) := by
      intro i hi
      rw [← Module.finrank_zero_iff (R := F), (f i).finrank_eq, (h i).2, if_neg]
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hi ⊢
      omega
    refine ⟨FurtherNotions.KahlerFloer.finite_cohomologyOver o F _, ?_⟩
    rw [e.finrank_eq, Module.finrank_directSum_of_subsingleton _ _ h0]
    simp only [fun i => (f i).finrank_eq.trans (h i).2, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    split_ifs <;> omega
  exact key _ rfl D o

/-! ### No strands -/

/-- For no strands there is no shift. -/
theorem floerDegree_empty (β : BraidGroup 0) (k : ℤ) : floerDegree β k = k := by
  have h : BraidGroup.exponentSum 0 = 1 := BraidGroup.hom_ext fun i => i.elim0
  simp [floerDegree, h]

/-- The cohomology for no strands is `ℤ/2` in degree zero and vanishes in the others. -/
theorem cohomology_empty {β : BraidGroup 0} (D : InvariantData 0 β) (k : ℤ) :
    (k = 0 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ 0 → Subsingleton (D.cohomology k)) :=
  ⟨fun hk => (floerCohomology_empty D _).1 ((floerDegree_empty β k).trans hk),
    fun hk => (floerCohomology_empty D _).2 ((floerDegree_empty β k).trans_ne hk)⟩

/-- With orientations it is the ring, in the same degree; orientations exist. -/
theorem cohomologyOver_empty {β : BraidGroup 0} (D : InvariantData 0 β) (R : Type) [CommRing R]
    (k : ℤ) :
    Nonempty (CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) ∧
      ∀ o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet,
        (k = 0 → Nonempty (D.cohomologyOver R o k ≃ₗ[R] R)) ∧
          (k ≠ 0 → Subsingleton (D.cohomologyOver R o k)) := by
  refine ⟨HeegaardFloer.PointOrientation.nonempty_coherentOrientation_zeroDim rfl _ _ _,
    fun o => ?_⟩
  have h0 : (0 : Slice 0) ∈ D.lagrangian := by simp [lagrangian_empty]
  have h := cohomologyOver_point D.floer rfl fibreVolume_zero (by simp [fibre_zero]) h0
    ⟨0, h0, Subsingleton.elim _ _⟩ R o (floerDegree β k)
  simp only [imageGrading_eq_grading, sub_self, Int.cast_eq_zero] at h
  exact ⟨fun hk => h.1 ((floerDegree_empty β k).trans hk),
    fun hk => h.2 (Int.cast_ne_zero.2 ((floerDegree_empty β k).trans_ne hk))⟩

/-! ### An unlinked unknot and the Euler characteristic -/

/-- Every braid is that of a word. -/
theorem exists_word {n : ℕ} (β : BraidGroup n) : ∃ w, BraidGroup.mk n (FreeGroup.mk w) = β :=
  (PresentedGroup.mk_surjective _ β).imp' FreeGroup.toWord fun g h => by
    rw [FreeGroup.mk_toWord]
    exact h

/-- Only finitely many of the Khovanov homology groups that make up one degree are nonzero. -/
theorem finite_support_homology_sub (F : Type) [Field F] (D : PD) (o : D.Orientation) (k : ℤ) :
    (Function.support fun i : ℤ => Module.finrank F (KhovanovB.homology F D o i (i - k))).Finite :=
  (finite_support_finrank_homology F o).preimage (f := fun i : ℤ => (i, i - k))
    fun _ _ _ _ h => (Prod.mk.inj h).1

/-- Over a field of characteristic zero the dimension in one degree is a sum of dimensions of
Khovanov homology groups. -/
theorem finrank_cohomologyOver_eq_finsum {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool))
    (F : Type) [Field F] [CharZero F] (D : InvariantData n (BraidGroup.mk n (FreeGroup.mk w)))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    Module.finrank F (D.cohomologyOver F o k) = ∑ᶠ i : ℤ, Module.finrank F
      (KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) := by
  have hfin := finite_support_homology_sub F (closureDiagram w) (closureOrientation w) k
  have := finiteDimensional_homology F (closureOrientation w)
  obtain ⟨e⟩ := cohomologyOver_closure hn w F D o k
  rw [e.finrank_eq, Module.finrank_directSum_of_subsingleton _ hfin.toFinset fun i hi =>
    Module.finrank_zero_iff.1 (by simpa using hi),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]

/-- The arcs of the closure of a braid whose letters cross at the positions `f j` and `f j + 1`. -/
def arcs {L : ℕ} (f : Fin L → ℕ) (d : Fin L × ZMod 4) : Fin L × ZMod 4 :=
  let next : ℕ → Equiv.Perm (Fin L) := fun p =>
    ((List.finRange L).filter fun j => p = f j ∨ p = f j + 1).formPerm
  let pos : ℕ := if d.2 = 0 ∨ d.2 = 1 then f d.1 + 1 else f d.1
  let side : Fin L → Bool → ZMod 4 := fun j below =>
    if pos = f j then (if below then 3 else 2) else (if below then 0 else 1)
  if d.2 = 0 ∨ d.2 = 3 then (next pos d.1, side (next pos d.1) false)
  else ((next pos).symm d.1, side ((next pos).symm d.1) true)

/-- The arcs depend on the positions alone. -/
theorem arcs_cast {L L' : ℕ} (h : L = L') (f : Fin L → ℕ) (f' : Fin L' → ℕ)
    (hf : ∀ j, f' (Fin.cast h j) = f j) (c : Fin L) (i : ZMod 4) :
    arcs f' (Fin.cast h c, i) = (Fin.cast h (arcs f (c, i)).1, (arcs f (c, i)).2) := by
  subst h
  obtain rfl : f' = f := funext hf
  rfl

/-- A strand without crossings closes up to a circle without crossings: the closure diagram of the
word on one more strand is that of the word with a disjoint circle, with the same orientation. -/
theorem isoCarrying_addStrand {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (o : (closureDiagram w).addLoop.Orientation) (ho : o.out = (closureOrientation w).out) :
    PD.IsoCarrying (closureDiagram w).addLoop
      (closureDiagram (n := n + 1) (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)))
      o.out (closureOrientation (n := n + 1) _).out := by
  set w' : List (Fin (n + 1 - 1) × Bool) :=
    w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)
  have h : w.length = w'.length := by simp [w']
  have hw : ∀ j, (w'.get (Fin.cast h j)).1.val = (w.get j).1.val ∧
      (w'.get (Fin.cast h j)).2 = (w.get j).2 := fun j => by simp [w']
  refine ⟨?_, finCongr h, 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · have hl : ∀ a ∈ w', (Fin.last n).val ≠ a.1.val ∧ (Fin.last n).val ≠ a.1.val + 1 := by
      simp only [w', List.mem_map]
      rintro _ ⟨a, -, rfl⟩
      have := a.1.isLt
      simp only [Fin.val_last]
      omega
    change (Finset.univ.filter fun p : Fin n =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card + 1 =
        (Finset.univ.filter fun p : Fin (n + 1) =>
          ∀ a ∈ w', p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
    rw [Fin.univ_castSuccEmb, Finset.filter_cons_of_pos _ _ _ _ hl, Finset.card_cons,
      Finset.filter_map, Finset.card_map]
    refine congrArg (· + 1) (congrArg Finset.card (Finset.filter_congr fun p _ => ?_))
    simp only [w', Function.comp_apply, List.forall_mem_map]
    rfl
  · simp only [Pi.zero_apply, add_zero]
    exact arcs_cast h (fun j => (w.get j).1.val) (fun j => (w'.get j).1.val) (fun j => (hw j).1) c i
  · change (decide (i + 0 = 1 ∨ i + 0 = 3) == (w'.get (Fin.cast h c)).2) = _
    rw [(hw c).2, add_zero]
    rfl
  · change decide (i + 0 = 0 ∨ i + 0 = 3) = _
    rw [add_zero, ho]
    rfl

/-- An added circle gives two copies of Khovanov homology, one degree up and one down. -/
theorem homology_addLoop (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (o' : D.addLoop.Orientation) (h : o'.out = o.out) (i j : ℤ) :
    Nonempty (KhovanovB.homology R D.addLoop o' i j ≃ₗ[R]
      KhovanovB.homology R D o i (j - 1) × KhovanovB.homology R D o i (j + 1)) := by
  have hs : D.addLoop.sign o' = D.sign o := funext fun c => by
    change (if ((o'.out (c, 0) == o'.out (c, 1)) != D.isOver (c, 1)) = true then (1 : ℤ) else -1) =
      if ((o.out (c, 0) == o.out (c, 1)) != D.isOver (c, 1)) = true then (1 : ℤ) else -1
    rw [h]
    rfl
  have key : ∀ σ σ' : Fin D.numCrossings → ℤ, σ' = σ →
      Nonempty (bracketHomology R D.addLoop (i + (Finset.univ.filter fun c => σ' c = -1).card)
        (j - (Finset.univ.filter fun c => σ' c = 1).card +
          2 * (Finset.univ.filter fun c => σ' c = -1).card) ≃ₗ[R]
        bracketHomology R D (i + (Finset.univ.filter fun c => σ c = -1).card)
          (j - 1 - (Finset.univ.filter fun c => σ c = 1).card +
            2 * (Finset.univ.filter fun c => σ c = -1).card) ×
        bracketHomology R D (i + (Finset.univ.filter fun c => σ c = -1).card)
          (j + 1 - (Finset.univ.filter fun c => σ c = 1).card +
            2 * (Finset.univ.filter fun c => σ c = -1).card)) := by
    rintro _ σ rfl
    generalize ((Finset.univ.filter fun c => σ c = 1).card : ℤ) = p
    generalize ((Finset.univ.filter fun c => σ c = -1).card : ℤ) = m
    rw [show j - 1 - p + 2 * m = j - p + 2 * m - 1 by ring,
      show j + 1 - p + 2 * m = j - p + 2 * m + 1 by ring]
    exact bracketHomology_addLoop R D _ _
  exact key (D.sign o) (D.addLoop.sign o') hs

/-- **An unlinked unknot:** over a field of characteristic zero a strand without crossings tensors
the cohomology with that of the unknot. -/
theorem cohomologyOver_addStrand {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n} (F : Type) [Field F]
    [CharZero F] (D : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β))
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D'.cohomologyOver F o' k ≃ₗ[F]
      D.cohomologyOver F o (k - 1) × D.cohomologyOver F o (k + 1)) := by
  obtain ⟨w, rfl⟩ := exists_word β
  let w' : List (Fin (n + 1 - 1) × Bool) :=
    w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)
  have key : ∀ β', BraidGroup.mk (n + 1) (FreeGroup.mk w') = β' → ∀ (D' : InvariantData (n + 1) β')
      (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet),
      Nonempty (D'.cohomologyOver F o' k ≃ₗ[F]
        D.cohomologyOver F o (k - 1) × D.cohomologyOver F o (k + 1)) := by
    rintro _ rfl D' o'
    have (l : ℤ) : Module.Finite F (D.cohomologyOver F o l) :=
      FurtherNotions.KahlerFloer.finite_cohomologyOver o F _
    have : Module.Finite F (D'.cohomologyOver F o' k) :=
      FurtherNotions.KahlerFloer.finite_cohomologyOver o' F _
    refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
    have := finiteDimensional_homology F (closureOrientation w)
    rw [finrank_cohomologyOver_eq_finsum (n := n + 1) (by omega) w' F D' o' k, Module.finrank_prod,
      finrank_cohomologyOver_eq_finsum hn w F D o, finrank_cohomologyOver_eq_finsum hn w F D o,
      ← finsum_add_distrib (finite_support_homology_sub F _ _ _)
        (finite_support_homology_sub F _ _ _)]
    refine finsum_congr fun i => ?_
    let o₁ : (closureDiagram w).addLoop.Orientation :=
      { closureOrientation w with loopDir := fun _ => true }
    obtain ⟨e₁⟩ := homology_isoCarrying_diagram F _ _ o₁ (closureOrientation w')
      (isoCarrying_addStrand w o₁ rfl) i (i - k)
    obtain ⟨e₂⟩ := homology_addLoop F (closureDiagram w) (closureOrientation w) o₁ rfl i (i - k)
    rw [e₁.finrank_eq, e₂.finrank_eq, Module.finrank_prod, add_comm, sub_sub, sub_sub_eq_add_sub,
      sub_add_eq_add_sub]
  exact key _ (BraidGroup.inclSucc_mk_mk n w).symm D' o'

/-- The Euler characteristic of Khovanov homology, with its two gradings made one, counts the
components of a diagram. -/
theorem finsum_finrank_homology (F : Type) [Field F] (D : PD) (o : D.Orientation) :
    ∑ᶠ p : ℤ × ℤ, ((p.1 - p.2).negOnePow : ℤ) *
      (Module.finrank F (KhovanovB.homology F D o p.1 p.2) : ℤ) = (-2) ^ D.numComponentsB := by
  let φ : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
  have hT : ∀ n : ℤ, φ (LaurentPolynomial.T n) = (n.negOnePow : ℤ) := fun n => by
    simp [φ, Int.negOnePow]
  have h := congrArg φ (finsum_negOnePow_finrank_homology F D.isPlanar o)
  have hfin := finite_support_finrank_homology F o
  rw [map_finsum φ (hfin.subset fun p hp hp' => hp (by simp [hp'])), map_sum] at h
  simp only [map_zsmul, map_mul, map_pow, map_add, hT, smul_eq_mul] at h
  have hm : ∀ a b : ℤ, ((a - b).negOnePow : ℤ) = a.negOnePow * b.negOnePow := fun a b => by
    rw [Int.negOnePow_sub, Units.val_mul]
  have hc : (Finset.univ.filter fun c => D.sign o c = 1).card +
      (Finset.univ.filter fun c => D.sign o c = -1).card = D.numCrossings := by
    have h1 : ∀ c, D.sign o c = -1 ↔ ¬ D.sign o c = 1 := fun c => by
      unfold PD.sign
      split_ifs <;> simp
    simp only [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hs : ∀ s : D.State, ((((Finset.univ.filter fun c => s c = true).card : ℤ) -
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤ) *
        (((((Finset.univ.filter fun c => s c = true).card : ℤ) -
          (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))).negOnePow : ℤ) *
          (((1 : ℤ).negOnePow : ℤ) + ((-1 : ℤ).negOnePow : ℤ)) ^ D.numCircles s) =
      (-1) ^ D.numCrossings * (-2) ^ D.numCircles s := fun s => by
    rw [← mul_assoc, ← Units.val_mul, ← Int.negOnePow_add, congrArg ((-1 : ℤ) ^ ·) hc.symm]
    generalize (Finset.univ.filter fun c => s c = true).card = r
    generalize (Finset.univ.filter fun c => D.sign o c = 1).card = p
    generalize (Finset.univ.filter fun c => D.sign o c = -1).card = m
    rw [show (r - m : ℤ) + (r - (-p + 2 * m)) = 2 * (r - 2 * m) + (p + m : ℕ) by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, Int.negOnePow_def, zpow_natCast]
    simp
  rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.mul_sum, D.sum_neg_two_pow_numCircles,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h
  rw [← h]
  exact finsum_congr fun p => by rw [hm, mul_right_comm]

/-- **The Euler characteristic only counts the components of the link**, the cycles of the
permutation of the braid, over every field. -/
theorem finsum_finrank_cohomologyOver {n : ℕ} {β : BraidGroup n} (F : Type) [Field F]
    (D : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank F (D.cohomologyOver F o k) : ℤ) =
      (-2) ^ numCycles (BraidGroup.toPerm n β) := by
  obtain ⟨h₀, h₁⟩ := isSpherePower_lagrangians D
  let s : ℤ := floerDegree β 0
  have e : ∀ (F : Type) [Field F],
      ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank F (D.cohomologyOver F o k) : ℤ) =
        (s.negOnePow : ℤ) *
          ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Nat.card {x // D.floer.HasDegree x k} : ℤ) := fun F _ => by
    rw [← SignedFloerSanity.finsum_finrank_cohomologyOver h₀ h₁ F o, mul_finsum]
    refine (finsum_congr fun k => ?_).trans (finsum_comp_equiv (Equiv.addRight s)
      (f := fun l => (s.negOnePow : ℤ) *
        ((l.negOnePow : ℤ) * (Module.finrank F (D.floer.cohomologyOver F o l) : ℤ))))
    have hk : floerDegree β k = k + s := by
      simp only [s, floerDegree]
      ring
    rw [Equiv.coe_addRight, ← mul_assoc, ← Units.val_mul, Int.negOnePow_add,
      mul_left_comm, Int.units_mul_self, mul_one]
    exact congrArg (fun l => (k.negOnePow : ℤ) *
      (Module.finrank F (D.floer.cohomologyOver F o l) : ℤ)) hk
  rw [e F, ← e ℚ]
  rcases n.eq_zero_or_pos with rfl | hn
  · have h := fun k => (cohomologyOver_empty D ℚ k).2 o
    rw [finsum_eq_single _ 0 fun k hk => by
      have := (h k).2 hk
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero],
      ((h 0).1 rfl).some.finrank_eq, numCycles_eq_natCard, Nat.card_of_isEmpty]
    simp
  obtain ⟨w, rfl⟩ := exists_word β
  have hk : ∀ k, (Module.finrank ℚ (D.cohomologyOver ℚ o k) : ℤ) = ∑ᶠ i : ℤ,
      (Module.finrank ℚ (KhovanovB.homology ℚ (closureDiagram w) (closureOrientation w) i (i - k)) :
        ℤ) := fun k => by
    rw [finrank_cohomologyOver_eq_finsum hn w ℚ D o k]
    exact map_finsum (Nat.castAddMonoidHom ℤ) (finite_support_homology_sub ℚ _ _ k)
  let σ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2, p.2 - p.1), fun q => (q.1 - q.2, q.1), fun p => by simp,
    fun q => by simp⟩
  have hσ := finsum_comp_equiv σ (f := fun p : ℤ × ℤ => ((p.1 - p.2).negOnePow : ℤ) *
    (Module.finrank ℚ (KhovanovB.homology ℚ _ (closureOrientation w) p.1 p.2) : ℤ))
  rw [← numComponents_closureDiagram,
    ← finsum_finrank_homology ℚ (closureDiagram w) (closureOrientation w), ← hσ, finsum_curry]
  · refine finsum_congr fun k => ?_
    rw [hk, mul_finsum]
    exact finsum_congr fun i => by simp [σ]
  · exact ((finite_support_finrank_homology ℚ (closureOrientation w)).preimage
      σ.injective.injOn).subset fun p hp hp' => hp (by
        simp only at hp' ⊢
        rw [hp', Nat.cast_zero, mul_zero])

/-- The same over the field with two elements.  So **the cohomology of no braid vanishes**. -/
theorem finsum_finrank_cohomology {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank (ZMod 2) (D.cohomology k) : ℤ) =
        (-2) ^ numCycles (BraidGroup.toPerm n β) ∧
      ∃ k, Nontrivial (D.cohomology k) := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  have h : ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank (ZMod 2) (D.cohomology k) : ℤ) =
      (-2) ^ numCycles (BraidGroup.toPerm n β) := by
    rw [← finsum_finrank_cohomologyOver (ZMod 2) D o]
    exact finsum_congr fun k => by rw [(cohomologyOver_zmod_two D o k).some.finrank_eq]
  refine ⟨h, ?_⟩
  by_contra! h'
  refine pow_ne_zero (numCycles (BraidGroup.toPerm n β)) (by decide : (-2 : ℤ) ≠ 0) (h ▸ ?_)
  exact finsum_eq_zero_of_forall_eq_zero fun k => by
    have := h' k
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-! ### Examples of data -/

/-- **The trivial braid on one strand has data**, with orientations, whose cohomology is that of the
unknot. -/
theorem exists_data_unknot : ∃ (D : InvariantData 1 1)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet), ∀ k : ℤ,
      (k = -1 ∨ k = 1 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2) ∧
        Nonempty (D.cohomologyOver ℤ o k ≃ₗ[ℤ] ℤ)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (D.cohomology k) ∧ Subsingleton (D.cohomologyOver ℤ o k)) := by
  obtain ⟨D⟩ := nonempty_data (1 : BraidGroup 1)
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  exact ⟨D, o, fun k => ⟨fun h => ⟨(cohomology_one_strand D k).1 h,
    (cohomologyOver_one_strand D ℤ o k).1 h⟩, fun h h' => ⟨(cohomology_one_strand D k).2 h h',
      (cohomologyOver_one_strand D ℤ o k).2 h h'⟩⟩⟩

/-- **So has the trefoil**: the rational cohomology of these data has dimension four, and their
cohomology modulo two is not zero. -/
theorem exists_data_trefoil : ∃ (D : InvariantData 2 (BraidGroup.σ 0 ^ 3))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet),
      (∃ k, Nontrivial (D.cohomology k)) ∧ ∀ k : ℤ, Module.finrank ℚ (D.cohomologyOver ℚ o k) =
        if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0 := by
  obtain ⟨D⟩ := nonempty_data (BraidGroup.σ 0 ^ 3 : BraidGroup 2)
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  exact ⟨D, o, (finsum_finrank_cohomology D).2, fun k => (finrank_cohomologyOver_trefoil ℚ D o k).2⟩

end SymplecticKhovanov.InvariantTest

end
