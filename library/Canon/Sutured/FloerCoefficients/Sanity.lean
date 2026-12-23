import Canon.Lemmas.StatementNotions.SuturedFloer.Coefficients
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedHomology
import Canon.Sutured.FloerCoefficients

/-!
# Tests for sutured Floer homology with coefficients

With coefficients in `ℤ` it is the homology over `ℤ`, and with those in the field with two elements
the homology modulo two, whatever the system of orientations.  Two generators of which the first
goes to `n` times the second have the scalars that `n` kills and those modulo `n`.  So the crossed
diagram of the shell has, for one system, the groups `ℤ/2` over `ℤ`, two dimensions over the field
with two elements and nothing over `ℚ`: the homology over a ring is that of the complex, not the
homology over `ℤ` tensored with the ring.
-/

namespace Sutured.Test.Coefficients

open scoped Manifold ContDiff TensorProduct
open Set HeegaardFloer StatementNotions.SuturedFloer

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {δ : SuturedManifold o} {D : BalancedDiagram δ} [Nonempty D.Surface]
  (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))

/-- With coefficients in `ℤ` it is the homology over `ℤ`. -/
theorem nonempty_int_equiv (J : T.Path) (or : T.Orientations) (G : Set D.Generator) :
    Nonempty (T.homologyWithCoefficients ℤ J or G ≃+ T.homology J or G) :=
  (nonempty_cyclesModBoundaries_equiv (TensorProduct.lid ℤ (↥G →₀ ℤ)) fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul r v => simp).map fun e => e.toAddEquiv

/-- Where no counted disc joins generators of `G`, the homology on `G` is free on `G`. -/
theorem nonempty_equiv_finsupp (R : Type*) [CommRing R] (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator)
    (h : ∀ x ∈ G, ∀ y ∈ G, or.signedCount J.1 x y (D.IsCounted x y) = 0) :
    Nonempty (T.homologyWithCoefficients R J or G ≃ₗ[R] (↥G →₀ R)) := by
  obtain ⟨e⟩ := nonempty_homologyWithCoefficients_equiv R J or G
  have h0 : (Finsupp.linearCombination R fun x : ↥G => ∑ᶠ y : ↥G, Finsupp.single y
      ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R)) = 0 :=
    Finsupp.lhom_ext fun x a => by simp [h x x.2]
  rw [h0] at e
  exact ⟨e.trans ((Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv))⟩

/-- Two generators of which the first goes to `n` times the second, and no other discs: the scalars
that `n` kills and the scalars modulo `n`. -/
theorem nonempty_equiv_of_two_generators (R : Type*) [CommRing R] (J : T.Path)
    (or : T.Orientations) {x y : D.Generator} (hxy : x ≠ y) {n : ℤ}
    (hn : or.signedCount J.1 x y (D.IsCounted x y) = n)
    (hx : or.signedCount J.1 x x (D.IsCounted x x) = 0)
    (hyx : or.signedCount J.1 y x (D.IsCounted y x) = 0)
    (hy : or.signedCount J.1 y y (D.IsCounted y y) = 0) :
    Nonempty (T.homologyWithCoefficients R J or {x, y} ≃ₗ[R]
      ↥(LinearMap.ker (LinearMap.lsmul R R (n : R))) × (R ⧸ Ideal.span {(n : R)})) := by
  classical
  set G : Set D.Generator := {x, y}
  let a : G := ⟨x, Or.inl rfl⟩
  let b : G := ⟨y, Or.inr rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  have hG : ∀ z : G, z = a ∨ z = b := fun z =>
    z.2.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have : Fintype G := ⟨{a, b}, fun z => by simpa using hG z⟩
  obtain ⟨e⟩ := nonempty_homologyWithCoefficients_equiv R J or G
  let f : (G →₀ R) ≃ₗ[R] R × R := LinearEquiv.ofLinearMap
    ((Finsupp.lapply a).prod (Finsupp.lapply b))
    ((Finsupp.lsingle a).coprod (Finsupp.lsingle b))
    (LinearMap.ext fun v => by simp [hab, hab.symm]) (Finsupp.lhom_ext fun z c => by
      rcases hG z with rfl | rfl <;> simp [hab, hab.symm])
  obtain ⟨e'⟩ := nonempty_cyclesModBoundaries_equiv f (δ := Finsupp.linearCombination R
      fun z : ↥G => ∑ᶠ w : ↥G, Finsupp.single w
        ((or.signedCount J.1 z w (D.IsCounted z w) : ℤ) : R))
    (ε := (LinearMap.inr R R R).comp ((LinearMap.lsmul R R (n : R)).comp (LinearMap.fst R R R)))
    fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add v w hv hw => simp only [map_add, hv, hw]
      | single z c => ?_
      rcases hG z with rfl | rfl
      · simp [f, FarFloer.finsum_single_apply, a, b, hx, hn, mul_comm]
      · simp [f, FarFloer.finsum_single_apply, a, b, hyx, hy, hab.symm]
  obtain ⟨g⟩ := nonempty_cyclesModBoundaries_prod_equiv (n : R)
  exact ⟨e.trans (e'.trans g)⟩

/-- Over the field with two elements it is the homology modulo two, whatever the system, where the
signed counts reduce to the counts modulo two. -/
theorem nonempty_zmod_two_equiv (J : T.Path) (or : T.Orientations)
    (h : ∀ x y : D.Generator, ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2) =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) :
    Nonempty (T.homologyWithCoefficients (ZMod 2) J or univ ≃ₗ[ZMod 2] D.homologyModTwo T J) :=
  nonempty_homologyWithCoefficients_equiv_homologyModTwo J or h

open FloerTheory.SuturedShellCount FloerTheory.SuturedShellSigns in
/-- On the crossed diagram of the shell two systems give over `ℤ` the groups `ℤ ⊕ ℤ` and `ℤ/2`.
Over the field with two elements both give two dimensions, and over `ℚ` they give two and none. -/
theorem exists_homologyWithCoefficients_crossed :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (or or' : T.Orientations),
      Nonempty (T.homologyWithCoefficients ℤ J or univ ≃+ ℤ × ℤ) ∧
      Nonempty (T.homologyWithCoefficients ℤ J or' univ ≃+ ZMod 2) ∧
      Nonempty (T.homologyWithCoefficients (ZMod 2) J or univ ≃+ ZMod 2 × ZMod 2) ∧
      Nonempty (T.homologyWithCoefficients (ZMod 2) J or' univ ≃+ ZMod 2 × ZMod 2) ∧
      Nonempty (T.homologyWithCoefficients ℚ J or univ ≃+ ℚ × ℚ) ∧
      Subsingleton (T.homologyWithCoefficients ℚ J or' univ) := by
  obtain ⟨T, J, or, or', -, ⟨e⟩, ⟨e'⟩⟩ := RoundedHomology.exists_homology_crossed
  have huniv : (univ : Set crossed.Generator) = {startGenerator, finishGenerator} :=
    (eq_univ_of_forall generator_eq_or).symm
  have key : ∀ (R : Type) [CommRing R] (or : T.Orientations),
      Nonempty (T.homologyWithCoefficients R J or univ ≃ₗ[R]
        ↥(LinearMap.ker (LinearMap.lsmul R R ((or.signedCount J.1 startGenerator finishGenerator
          (crossed.IsCounted startGenerator finishGenerator) : ℤ) : R))) ×
        (R ⧸ Ideal.span {((or.signedCount J.1 startGenerator finishGenerator
          (crossed.IsCounted startGenerator finishGenerator) : ℤ) : R)})) := by
    intro R _ or
    have hz := fun a b hab => signedCount_eq_zero or (RoundedHomology.hasTwoBigonClasses J) a b hab
    rw [huniv]
    exact nonempty_equiv_of_two_generators T R J or startGenerator_ne rfl
      (hz _ _ fun h => startGenerator_ne h.2) (hz _ _ fun h => startGenerator_ne h.2)
      (hz _ _ fun h => startGenerator_ne h.1.symm)
  have hzero : ∀ (R : Type) [CommRing R] (r : R), r = 0 →
      Nonempty ((↥(LinearMap.ker (LinearMap.lsmul R R r)) × (R ⧸ Ideal.span {r})) ≃+ R × R) := by
    rintro R _ r rfl
    exact ⟨(((LinearEquiv.ofEq _ _ (by simp [LinearMap.ker_zero])).trans
      Submodule.topEquiv).prodCongr (Submodule.quotEquivOfEqBot _ (by simp))).toAddEquiv⟩
  have hunit : ∀ (R : Type) [CommRing R] (r : R), r ∈ nonZeroDivisors R →
      Subsingleton ↥(LinearMap.ker (LinearMap.lsmul R R r)) := fun R _ r hr =>
    ⟨fun v w => Subtype.ext ((mul_left_mem_nonZeroDivisors_eq_zero_iff hr).1 v.2 |>.trans
      ((mul_left_mem_nonZeroDivisors_eq_zero_iff hr).1 w.2).symm)⟩
  have hfin : ∀ or : T.Orientations, or.signedCount J.1 startGenerator finishGenerator
      (crossed.IsCounted startGenerator finishGenerator) ≠ 0 →
      Nat.card (T.homology J or univ) = (or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator)).natAbs := by
    intro or hn
    obtain ⟨a⟩ := key ℤ or
    obtain ⟨b⟩ := nonempty_int_equiv T J or univ
    have := hunit ℤ _ (mem_nonZeroDivisors_of_ne_zero (by simpa using hn))
    rw [← Nat.card_congr b.toEquiv, Nat.card_congr a.toEquiv, Nat.card_prod, Nat.card_unique,
      one_mul]
    simp [Nat.card_congr (Int.quotientSpanEquivZMod _).toEquiv]
  have h0 : or.signedCount J.1 startGenerator finishGenerator
      (crossed.IsCounted startGenerator finishGenerator) = 0 := by
    by_contra hn
    have := hfin or hn
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_zero_of_infinite] at this
    exact hn (Int.natAbs_eq_zero.1 this.symm)
  have hne : or'.signedCount J.1 startGenerator finishGenerator
      (crossed.IsCounted startGenerator finishGenerator) ≠ 0 := fun hn => by
    obtain ⟨a⟩ := key ℤ or'
    obtain ⟨b⟩ := nonempty_int_equiv T J or' univ
    obtain ⟨c⟩ := hzero ℤ _ (by simpa using hn)
    exact not_finite_iff_infinite.2 inferInstance (Finite.of_equiv (ZMod 2)
      (e'.symm.trans (b.symm.trans (a.toAddEquiv.trans c))).toEquiv : Finite (ℤ × ℤ))
  have h2 := hfin or' hne
  rw [Nat.card_congr e'.toEquiv, Nat.card_zmod] at h2
  have hmod : ((or'.signedCount J.1 startGenerator finishGenerator
      (crossed.IsCounted startGenerator finishGenerator) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Int.natCast_dvd.2 (h2 ▸ dvd_rfl))
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, crossed, inferInstance, T, J, or, or',
    (nonempty_int_equiv T J or univ).map fun a => a.trans e,
    (nonempty_int_equiv T J or' univ).map fun a => a.trans e', ?_, ?_, ?_, ?_⟩
  · obtain ⟨a⟩ := key (ZMod 2) or
    exact (hzero _ _ (by rw [h0, Int.cast_zero])).map fun b => a.toAddEquiv.trans b
  · obtain ⟨a⟩ := key (ZMod 2) or'
    exact (hzero _ _ hmod).map fun b => a.toAddEquiv.trans b
  · obtain ⟨a⟩ := key ℚ or
    exact (hzero _ _ (by rw [h0, Int.cast_zero])).map fun b => a.toAddEquiv.trans b
  · obtain ⟨a⟩ := key ℚ or'
    have hr := Int.cast_ne_zero (α := ℚ).2 hne
    have := hunit ℚ _ (mem_nonZeroDivisors_of_ne_zero hr)
    have : Subsingleton (ℚ ⧸ Ideal.span {((or'.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator) : ℤ) : ℚ)}) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hr.isUnit)
    exact a.toEquiv.subsingleton

end

end Sutured.Test.Coefficients
