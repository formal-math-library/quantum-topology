import Canon.Lemmas.Checks.Sutured.FloerComplex
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.FurtherNotions.SuturedCoefficients
import Canon.Lemmas.FurtherNotions.SuturedPaths.Square
import Canon.Lemmas.StatementNotions.SuturedFloer.Coefficients
import Canon.Models.FurtherNotions.ShellGroups
import Canon.Models.FurtherNotions.SuturedCoefficients.CrossedDisks
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.Floer.Coefficients

/-!
# Tests for sutured Floer homology with coefficients in a ring

It is the homology of the complex over `ℤ` tensored with the ring; so with coefficients in `ℤ` it is
the homology over `ℤ`, which is the sum of the groups of the relative `Spin^c` structures, and with
those in the field with two elements the homology modulo two, whatever the system of orientations.
The ball with one suture has the ring itself. Two generators of which the first goes to `n` times
the second have the scalars that `n` kills and those modulo `n`.

In the crossed diagram of the shell two curves cross twice. Its counted discs are those of the two
bigons: the tests give their Maslov indices, multiplicities and signs, and the homology is that of
the sum of the two signs. So for one system a generic path gives two copies of the ring, and for
another `ℤ/2` over `ℤ`, two dimensions over the field with two elements and nothing over `ℚ`: the
homology over a ring is that of the complex, not the homology over `ℤ` tensored with the ring.
-/

open Set HeegaardFloer Sutured Sutured.Test
open StatementNotions.SuturedFloer

namespace FurtherNotions.SuturedCoefficients

open scoped DirectSum Manifold ContDiff TensorProduct

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {δ : SuturedManifold o} {D : BalancedDiagram δ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- It is the homology of the complex over `ℤ` tensored with the ring. -/
theorem nonempty_tensor_equiv (R : Type*) [CommRing R] (J : T.Path) (or : T.Orientations) :
    Nonempty (suturedFloerHomology R J or ≃ₗ[R] T.homologyWithCoefficients R J or univ) := by
  classical
  have := FarFloer.Sutured.finite_generator (D := D)
  have : Fintype D.Generator := Fintype.ofFinite _
  obtain ⟨e⟩ := nonempty_homologyWithCoefficients_equiv R J or univ
  obtain ⟨f⟩ := nonempty_cyclesModBoundaries_equiv
    (δ := Finsupp.linearCombination R fun x : ↥(univ : Set D.Generator) =>
      ∑ᶠ y : ↥(univ : Set D.Generator), Finsupp.single y
        ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R))
    (ε := Finsupp.linearCombination R fun x : D.Generator => ∑ᶠ y : D.Generator,
      Finsupp.single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R))
    (Finsupp.domLCongr (Equiv.Set.univ D.Generator)) fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | single x a => ?_
      ext z
      simp [Finsupp.domLCongr_apply, FarFloer.finsum_single_apply]
  exact ⟨(e.trans f).symm⟩

/-- With coefficients in `ℤ` it is the homology over `ℤ`. -/
theorem nonempty_int_equiv (J : T.Path) (or : T.Orientations) :
    Nonempty (suturedFloerHomology ℤ J or ≃+ T.homology J or univ) := by
  obtain ⟨e⟩ := nonempty_tensor_equiv ℤ J or
  obtain ⟨f⟩ := nonempty_cyclesModBoundaries_equiv
    (δ := (or.signedDifferential J.1 D.IsCounted univ).baseChange ℤ)
    (ε := or.signedDifferential J.1 D.IsCounted univ)
    (TensorProduct.lid ℤ (↥(univ : Set D.Generator) →₀ ℤ)) fun v => by
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul r v => simp
  exact ⟨e.toAddEquiv.trans f.toAddEquiv⟩

/-- **The homology splits along the relative `Spin^c` structures**: over `ℤ` it is the direct sum of
the groups of the structures. -/
theorem nonempty_int_equiv_directSum (J : T.Path) (or : T.Orientations) :
    Nonempty (suturedFloerHomology ℤ J or ≃+ ⨁ s : δ.Spinc, T.spincHomology J or s) := by
  obtain ⟨e⟩ := nonempty_int_equiv J or
  obtain ⟨f⟩ := FarFloer.Sutured.nonempty_homology_equiv_directSum_spincHomology J or univ
    (fun _ => True) fun _ _ _ => Iff.rfl
  exact ⟨e.trans (f.trans (DirectSum.equivCongrLeft (Equiv.subtypeUnivEquiv fun _ => trivial)))⟩

open CategoryTheory FloerAnalysis.BrokenCount in
/-- At a generic path of an admissible diagram the differential over the ring squares to zero, and
the homology is that of the chain complex in Mathlib's sense. -/
theorem holdsForGenericPath_homology_iso (R : Type) [CommRing R] (hD : D.IsAdmissible)
    (or : T.Orientations) : T.HoldsForGenericPath fun J =>
      ∃ (d : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R)) (h : d ∘ₗ d = 0),
        (∀ x y, d (Finsupp.single x 1) y =
          ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R)) ∧
        Nonempty (suturedFloerHomology R J or ≅ (ShortComplex.moduleCatMk d d h).homology) := by
  classical
  have := FarFloer.Sutured.finite_generator (D := D)
  have := Fintype.ofFinite D.Generator
  refine (SuturedPaths.holdsForGenericPath_signedDifferential_comp_self hD or).mono fun J hJ => ?_
  let n (x y : D.Generator) : ℤ := or.signedCount J.1 x y (D.IsCounted x y)
  have h0 (x z) : ∑ y, n x y * n y z = 0 :=
    ((Equiv.Set.univ D.Generator).sum_comp fun y => n x y * n y z).symm.trans
      ((comp_single_apply (fun a b : ↥(univ : Set D.Generator) => n a b)
        (fun a b : ↥(univ : Set D.Generator) => n a b) ⟨x, trivial⟩ ⟨z, trivial⟩).symm.trans
        (DFunLike.congr_fun (LinearMap.congr_fun hJ.1 _) _))
  let d := Finsupp.linearCombination R fun x => ∑ᶠ y, Finsupp.single y (n x y : R)
  have h : d ∘ₗ d = 0 := Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z =>
    (comp_single_apply _ _ x z).trans (by simpa using congrArg (Int.cast : ℤ → R) (h0 x z)))
  exact ⟨d, h, linearCombination_single_apply _,
    nonempty_suturedFloerHomology_iso R J or (fun x => by simp [d, n]) h⟩

/-- Where no counted disc joins generators, the homology is free on them. -/
theorem nonempty_equiv_finsupp (R : Type*) [CommRing R] (J : T.Path) (or : T.Orientations)
    (h : ∀ x y, or.signedCount J.1 x y (D.IsCounted x y) = 0) :
    Nonempty (suturedFloerHomology R J or ≃ₗ[R] (D.Generator →₀ R)) := by
  have h0 : (Finsupp.linearCombination R fun x : D.Generator => ∑ᶠ y : D.Generator,
      Finsupp.single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R)) = 0 :=
    Finsupp.lhom_ext fun x a => by simp [h x]
  rw [suturedFloerHomology, h0]
  exact ⟨(Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)⟩

instance : Nonempty ballDiagram.Surface := inferInstanceAs (Nonempty ℂ)

/-- Example: the ball with one suture has the ring of coefficients. -/
theorem nonempty_ball_equiv (R : Type*) [CommRing R]
    (T : SurfaceFloerData (range ∘ ballDiagram.lower) (range ∘ ballDiagram.upper)) (J : T.Path)
    (or : T.Orientations) : Nonempty (suturedFloerHomology R J or ≃ₗ[R] R) := by
  have : Subsingleton ballDiagram.Generator := ⟨by
    rintro ⟨_, ⟨p, _, rfl⟩, _⟩ ⟨_, ⟨q, _, rfl⟩, _⟩
    obtain rfl : p = q := funext fun i => i.elim0
    rfl⟩
  let p : Fin ballDiagram.size → ballDiagram.Surface := fun i => i.elim0
  let x₀ : ballDiagram.Generator := ⟨SymmetricProductSpace.mk p,
    ⟨p, fun i => i.elim0, rfl⟩, ⟨p, fun i => i.elim0, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_equiv_finsupp R J or fun x y => by
    simp [CoherentOrientation.signedCount, ballDiagram.not_isCounted_of_size_eq_zero rfl]
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv R R x₀)⟩

/-- Two generators of which the first goes to `n` times the second, and no other discs: the scalars
that `n` kills and the scalars modulo `n`. -/
theorem nonempty_equiv_of_two_generators (R : Type*) [CommRing R] (J : T.Path)
    (or : T.Orientations) {x y : D.Generator} (hxy : x ≠ y) (hG : ∀ z, z = x ∨ z = y) {n : ℤ}
    (hn : or.signedCount J.1 x y (D.IsCounted x y) = n)
    (hx : or.signedCount J.1 x x (D.IsCounted x x) = 0)
    (hyx : or.signedCount J.1 y x (D.IsCounted y x) = 0)
    (hy : or.signedCount J.1 y y (D.IsCounted y y) = 0) :
    Nonempty (suturedFloerHomology R J or ≃ₗ[R]
      ↥(LinearMap.ker (LinearMap.lsmul R R (n : R))) × (R ⧸ Ideal.span {(n : R)})) := by
  classical
  have : Fintype D.Generator := ⟨{x, y}, fun z => by simpa using hG z⟩
  let f : (D.Generator →₀ R) ≃ₗ[R] R × R := LinearEquiv.ofLinearMap
    ((Finsupp.lapply x).prod (Finsupp.lapply y))
    ((Finsupp.lsingle x).coprod (Finsupp.lsingle y))
    (LinearMap.ext fun v => by simp [hxy, hxy.symm]) (Finsupp.lhom_ext fun z c => by
      rcases hG z with rfl | rfl <;> simp [hxy, hxy.symm])
  obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv f (δ := Finsupp.linearCombination R
      fun z : D.Generator => ∑ᶠ w : D.Generator, Finsupp.single w
        ((or.signedCount J.1 z w (D.IsCounted z w) : ℤ) : R))
    (ε := (LinearMap.inr R R R).comp ((LinearMap.lsmul R R (n : R)).comp (LinearMap.fst R R R)))
    fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add v w hv hw => simp only [map_add, hv, hw]
      | single z c => ?_
      rcases hG z with rfl | rfl
      · simp [f, FarFloer.finsum_single_apply, hx, hn, mul_comm]
      · simp [f, FarFloer.finsum_single_apply, hyx, hy, hxy.symm]
  obtain ⟨g⟩ := nonempty_cyclesModBoundaries_prod_equiv (n : R)
  exact ⟨e.trans g⟩

/-- Over the field with two elements it is the homology modulo two, whatever the system, where the
signed counts reduce to the counts modulo two. -/
theorem nonempty_zmod_two_equiv (J : T.Path) (or : T.Orientations)
    (h : ∀ x y : D.Generator, ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2) =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) :
    Nonempty (suturedFloerHomology (ZMod 2) J or ≃ₗ[ZMod 2] D.homologyModTwo T J) :=
  nonempty_suturedFloerHomology_equiv_homologyModTwo J or h

open FloerTheory.SuturedShellCount FloerTheory.SuturedShellSigns

/-- **The discs that the crossed diagram counts** are those of its two bigons. Each bigon has the
one Maslov index `1`, covers its own centre once and neither the centre of the other bigon nor the
outer regions. For all data and every path the homology is given by the signed number of discs: it
is the scalars that the number kills and those modulo it. -/
theorem nonempty_crossed_equiv (R : Type*) [CommRing R]
    {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)} (J : T.Path)
    (or : T.Orientations) :
    (∀ s : Bool, (∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk lowerSet upperSet
        (bigonClass s) μ ↔ μ = 1) ∧
      (∀ (t : Bool) (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet
        (centre t) (bigonClass s) n ↔ n = if s = t then 1 else 0) ∧
      ∀ p ∈ crossed.outerRegions, ∀ n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk
        lowerSet upperSet p (bigonClass s) n ↔ n = 0) ∧
    ∀ n : ℤ, or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator) = n →
      Nonempty (suturedFloerHomology R J or ≃ₗ[R]
        ↥(LinearMap.ker (LinearMap.lsmul R R (n : R))) × (R ⧸ Ideal.span {(n : R)})) := by
  refine ⟨fun s => ⟨hasClassMaslovIndex_bigonClass_iff s, fun t n => ?_,
    (isCounted_bigonClass s).2⟩, fun n hn => ?_⟩
  · obtain ⟨f, hf, h₁, h₀⟩ := exists_domain s
    have hoff := shape_mem_offCurves t (z := 0) (by simp)
    refine (hf _ hoff n).trans ?_
    split_ifs with h
    · subst h
      rw [h₁ _ hoff ⟨0, by simp, rfl⟩]
    · obtain rfl : s = !t := by cases s <;> cases t <;> simp_all
      rw [h₀ _ hoff (centre_notMem t)]
  · have hz := fun a b hab =>
      signedCount_eq_zero or (RoundedHomology.hasTwoBigonClasses J) a b hab
    exact nonempty_equiv_of_two_generators R J or startGenerator_ne generator_eq_or hn
      (hz _ _ fun h => startGenerator_ne h.2) (hz _ _ fun h => startGenerator_ne h.2)
      (hz _ _ fun h => startGenerator_ne h.1.symm)

/-- At some path each bigon has one disc, with a sign in every system, and the homology is that of
the sum of the two signs. -/
theorem exists_discs_crossed :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
      (O : Bool → Set C(Metric.closedBall (0 : ℂ) 1, crossed.SymProduct)),
      (∀ s : Bool, unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1
        (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
        (startGenerator : crossed.SymProduct) (finishGenerator : crossed.SymProduct)
        (bigonClass s) = {O s}) ∧
      ∀ or : T.Orientations, ∃ ε : Bool → ℤˣ,
        (∀ s : Bool, or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s)
          (O s) = ε s) ∧
        ∀ (R : Type) [CommRing R], Nonempty (suturedFloerHomology R J or ≃ₗ[R]
          ↥(LinearMap.ker (LinearMap.lsmul R R ((ε false + ε true : ℤ) : R))) ×
            (R ⧸ Ideal.span {((ε false + ε true : ℤ) : R)})) := by
  obtain ⟨T, J, O, hO, -, hs⟩ := exists_path_crossed
  refine ⟨T, J, O, hO, fun or => ?_⟩
  obtain ⟨hsum, hε⟩ := hs or
  choose ε hε using fun s => (show ∃ e : ℤˣ, or.diskSign J.1 (x := startGenerator)
    (y := finishGenerator) (bigonClass s) (O s) = e from
      (hε s).elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩)
  refine ⟨ε, hε, fun R _ => (nonempty_crossed_equiv R J or).2 _ (hsum.trans ?_)⟩
  rw [Fintype.sum_bool, hε, hε, add_comm]

/-- Over `ℤ` the homology has as many elements as there are discs with signs, and infinitely many
where the signs cancel. -/
theorem natCard_crossed {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)}
    (J : T.Path) (or : T.Orientations) :
    Nat.card (suturedFloerHomology ℤ J or) = (or.signedCount J.1 startGenerator finishGenerator
      (crossed.IsCounted startGenerator finishGenerator)).natAbs := by
  obtain ⟨a⟩ := (nonempty_crossed_equiv ℤ J or).2 _ rfl
  rw [Nat.card_congr a.toEquiv, Nat.card_prod,
    Nat.card_congr (Int.quotientSpanEquivZMod _).toEquiv, Nat.card_zmod, Int.cast_id]
  by_cases hn : or.signedCount J.1 startGenerator finishGenerator
      (crossed.IsCounted startGenerator finishGenerator) = 0
  · rw [hn, Int.natAbs_zero, mul_zero]
  · have h1 : LinearMap.ker (LinearMap.lsmul ℤ ℤ (or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator))) = ⊥ :=
      LinearMap.ker_eq_bot'.2 fun m hm => (mul_eq_zero.1 hm).resolve_left hn
    rw [h1, Nat.card_unique, one_mul]

/-- **Example**: the crossed diagram of the shell is admissible. For one system of orientations the
signs of its two discs cancel, and a generic path gives two copies of the ring. For another they add
up, and it gives `ℤ/2` over `ℤ`, two dimensions over the field with two elements and nothing
over `ℚ`. -/
theorem holdsForGenericPath_crossed :
    crossed.IsAdmissible ∧
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper))
      (or or' : T.Orientations),
      (T.HoldsForGenericPath fun J => ∀ (R : Type) [CommRing R],
        Nonempty (suturedFloerHomology R J or ≃ₗ[R] R × R)) ∧
      T.HoldsForGenericPath fun J => Nonempty (suturedFloerHomology ℤ J or' ≃+ ZMod 2) ∧
        Nonempty (suturedFloerHomology (ZMod 2) J or' ≃ₗ[ZMod 2] ZMod 2 × ZMod 2) ∧
        Subsingleton (suturedFloerHomology ℚ J or') := by
  obtain ⟨T, J₀, or, or', h, h', ⟨e⟩, ⟨e'⟩⟩ := ShellGroups.exists_groups
  have hcard : ∀ (J : T.Path) (or : T.Orientations), Nat.card (T.homology J or univ) =
      (or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator)).natAbs := fun J or => by
    obtain ⟨b⟩ := nonempty_int_equiv J or
    rw [← natCard_crossed J or, Nat.card_congr b.toEquiv]
  have hzero : ∀ (R : Type) [CommRing R] (J : T.Path) (or : T.Orientations),
      ((or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator) : ℤ) : R) = 0 →
      Nonempty (suturedFloerHomology R J or ≃ₗ[R] R × R) := fun R _ J or h0 => by
    obtain ⟨a⟩ := (nonempty_crossed_equiv R J or).2 _ rfl
    rw [h0] at a
    exact ⟨a.trans (((LinearEquiv.ofEq _ _ (by simp [LinearMap.ker_zero])).trans
      Submodule.topEquiv).prodCongr (Submodule.quotEquivOfEqBot _ (by simp)))⟩
  refine ⟨Shell.isAdmissible_crossed, T, or, or', h.mono fun J hJ R _ => hzero R J or ?_,
    h'.mono fun J hJ => ?_⟩
  · have h0 := hcard J or
    rw [Nat.card_congr (hJ.1.some.trans e).toEquiv, Nat.card_eq_zero_of_infinite] at h0
    rw [Int.natAbs_eq_zero.1 h0.symm, Int.cast_zero]
  · have h2 := hcard J or'
    rw [Nat.card_congr (hJ.1.some.trans e').toEquiv, Nat.card_zmod] at h2
    obtain ⟨b⟩ := nonempty_int_equiv J or'
    refine ⟨⟨b.trans (hJ.1.some.trans e')⟩, hzero _ J or'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Int.natCast_dvd.2 (h2 ▸ dvd_rfl))), ?_⟩
    obtain ⟨a⟩ := (nonempty_crossed_equiv ℚ J or').2 _ rfl
    have hr : ((or'.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator) : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.2 fun h0 => by simp [h0] at h2
    have h1 : LinearMap.ker (LinearMap.lsmul ℚ ℚ ((or'.signedCount J.1 startGenerator
        finishGenerator (crossed.IsCounted startGenerator finishGenerator) : ℤ) : ℚ)) = ⊥ :=
      LinearMap.ker_eq_bot'.2 fun m hm => (mul_eq_zero.1 hm).resolve_left hr
    rw [h1] at a
    have := Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hr.isUnit)
    exact a.toEquiv.subsingleton

/-- So some diagram has a system with the groups `ℤ ⊕ ℤ` and another with `ℤ/2`. Over the field with
two elements both give two dimensions, and over `ℚ` they give two and none. -/
theorem exists_suturedFloerHomology_crossed :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (or or' : T.Orientations), D.size = 1 ∧
      Nonempty (suturedFloerHomology ℤ J or ≃+ ℤ × ℤ) ∧
      Nonempty (suturedFloerHomology ℤ J or' ≃+ ZMod 2) ∧
      Nonempty (suturedFloerHomology (ZMod 2) J or ≃+ ZMod 2 × ZMod 2) ∧
      Nonempty (suturedFloerHomology (ZMod 2) J or' ≃+ ZMod 2 × ZMod 2) ∧
      Nonempty (suturedFloerHomology ℚ J or ≃+ ℚ × ℚ) ∧
      Subsingleton (suturedFloerHomology ℚ J or') := by
  obtain ⟨-, T, or, or', h, h'⟩ := holdsForGenericPath_crossed
  obtain ⟨J, hJ, ⟨a⟩, ⟨b⟩, hQ⟩ := h.exists_and h'
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, or, or', rfl, (hJ ℤ).map (·.toAddEquiv), ⟨a⟩,
    (hJ (ZMod 2)).map (·.toAddEquiv), ⟨b.toAddEquiv⟩, (hJ ℚ).map (·.toAddEquiv), hQ⟩

end

end FurtherNotions.SuturedCoefficients
