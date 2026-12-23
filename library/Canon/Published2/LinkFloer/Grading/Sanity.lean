/-
Tests for relative gradings of diagrams of links and for the filtered type of their complexes.
-/
import Canon.FloerAnalysis.FilteredHomotopy.Sanity
import Canon.Lemmas.Links2.LinkFloer.NoPath
import Canon.Lemmas.Links2.LinkFloer.SphereAlexander
import Canon.Lemmas.Links2.LinkFloer.SphereDifferential
import Canon.Models.FloerAnalysis.FreeFilteredComplex
import Canon.Published2.LinkFloer.Diagram.Sanity
import Canon.Published2.LinkFloer.Grading

/-!
# Tests for relative gradings and the filtered type

* Relative gradings: on the sphere with two great circles and two basepoints of each kind the two
  generators differ by one in the Maslov grading.  They differ by one in the Alexander grading for
  the basepoints of the unknot, and not at all for those of the unlink; so constants are no
  Alexander grading of the first diagram.
* Relative gradings can be shifted, differ by constants on generators joined by classes, and the
  normalised gradings of the link Floer complex are among them.
* The type: the complex of the diagram of the unknot, with the differential `-1 ↦ (U₀ + U₁) · 1`,
  has the type of itself, not that of a complex of the unlink, and not that of the same diagram when
  no disc is counted.
-/

namespace Published2.LinkFloer.GradingSanity

open Set FloerAnalysis HeegaardFloer HeegaardFloer.SphereMaslov
open FloerAnalysis.SpherePair
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

/-! ### Relative gradings -/

/-- Multiplicities at the basepoints of the diagram of the unknot. -/
theorem alexanderDifference_unknot (nw nz : Fin 2 → ℤ) (κ : Sphere.unknot.Component) :
    Sphere.unknot.alexanderDifference nw nz κ = nz 0 + nz 1 - (nw 0 + nw 1) := by
  classical
  unfold LinkDiagram.alexanderDifference
  rw [Finset.filter_true_of_mem (p := fun j => Sphere.unknot.componentOfZ j = κ)
      fun _ _ => Sphere.component_unknot_eq _ _,
    Finset.filter_true_of_mem (p := fun i => Sphere.unknot.componentOfW i = κ)
      fun _ _ => Sphere.component_unknot_eq _ _]
  exact congrArg₂ (· - ·) (Fin.sum_univ_two nz) (Fin.sum_univ_two nw)

/-- Example. On the sphere with the basepoints of a diagram of the unknot, the generators `1` and
`-1` have the Maslov gradings `0`, `-1` and the Alexander gradings `0`, `-1`. -/
theorem isRelativeGrading_unknot :
    Sphere.unknot.IsRelativeGrading grade fun x _ => (grade x : ℚ) where
  maslov_sub := by
    rintro x y m ⟨φ, μ, nw, hμ, hw, rfl⟩
    exact (maslovDifference_eq hμ hw).symm
  alexander_sub x y φ nw nz hw hz κ := by
    rw [alexanderDifference_unknot nw nz κ, ← Int.cast_sub, Sphere.grade_sub_grade x y φ hw hz]

/-- Points of the second kind and of the first kind with the same number lie on one component of the
link of the diagram of the unlink. -/
theorem componentOfZ_unlink (j : Fin 2) :
    Sphere.unlink.componentOfZ j = Sphere.unlink.componentOfW j :=
  (DiagramSanity.componentOfW_eq (D := Sphere.unlink) (Sphere.linkDiagram_mem (hσ := _) (hτ := _)).1
    (Sphere.linkDiagram_mem (hσ := _) (hτ := _)).2 j).1.symm

/-- Example. With the basepoints of a diagram of the unlink on the same circles the Maslov grading
is the same, but the Alexander gradings of the two generators agree. -/
theorem isRelativeGrading_unlink : Sphere.unlink.IsRelativeGrading grade 0 where
  maslov_sub := by
    rintro x y m ⟨φ, μ, nw, hμ, hw, rfl⟩
    exact (maslovDifference_eq hμ hw).symm
  alexander_sub x y φ nw nz hw hz κ := by
    classical
    obtain ⟨n, hg, -, hn⟩ := Sphere.exists_turns x y φ
    have h0 : nw (0 : Fin 2) = n 0 := hn 0 (regionPoint 0) _ (im_regionPoint_ne_zero 0)
      (norm_regionPoint_ne_one 0) (sameRegion_regionPoint_iff.2 rfl) (hw (0 : Fin 2))
    have h3 : nw (1 : Fin 2) = n 3 := hn 3 (regionPoint 3) _ (im_regionPoint_ne_zero 3)
      (norm_regionPoint_ne_one 3) (sameRegion_regionPoint_iff.2 rfl) (hw (1 : Fin 2))
    have h0' : nz (0 : Fin 2) = n 0 := hn 0 (Complex.I / 3) _ (by simp) (by simp)
      (by simp [SameRegion, regionPoint]; norm_num) (hz (0 : Fin 2))
    have h3' : nz (1 : Fin 2) = n 3 := hn 3 (-(3 * Complex.I)) _ (by simp) (by simp)
      (by simp [SameRegion, regionPoint]; norm_num) (hz (1 : Fin 2))
    have h : ∀ j, nz j = nw j := fun j => by
      revert j
      exact Fin.forall_fin_two.2 ⟨h0'.trans h0.symm, h3'.trans h3.symm⟩
    have hc : ∀ j, Sphere.unlink.componentOfZ j = κ ↔ Sphere.unlink.componentOfW j = κ := fun j => by
      rw [componentOfZ_unlink j]
    unfold LinkDiagram.alexanderDifference
    simp [h, hc]

/-- Value. Every relative grading of the diagram of the unknot has differences one. -/
theorem sub_unknot {M : Sphere.unknot.Generator → ℤ}
    {A : Sphere.unknot.Generator → Sphere.unknot.Component → ℚ}
    (h : Sphere.unknot.IsRelativeGrading M A) (κ : Sphere.unknot.Component) :
    M plus - M minus = 1 ∧ A plus κ - A minus κ = 1 := by
  obtain ⟨φ, hμ, hn⟩ := Sphere.exists_class_plus_minus
  have hr : ∀ i : Fin 4, IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper)
      (regionPoint i : OnePoint ℂ) φ (if i = 1 then 1 else 0) := fun i =>
    hn i (regionPoint i) (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i)
      (sameRegion_regionPoint_iff.2 rfl)
  have hw : ∀ i : Fin 2, IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper)
      (diagram.w i) φ 0 := Fin.forall_fin_two.2 ⟨hr 0, hr 3⟩
  have hz : ∀ j : Fin 2, IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper)
      (Sphere.unknot.z j) φ (![0, 1] j) := Fin.forall_fin_two.2 ⟨hr 2, hr 1⟩
  refine ⟨h.maslov_sub _ _ _ ⟨φ, 1, fun _ => 0, hμ, hw, by simp [maslovDifference]⟩, ?_⟩
  rw [h.alexander_sub _ _ φ (fun _ => 0) ![0, 1] hw hz κ]
  exact (congrArg _ (alexanderDifference_unknot (fun _ => 0) ![0, 1] κ)).trans (by simp)

/-- Constants are no relative Alexander grading of the diagram of the unknot. -/
theorem not_isRelativeGrading_zero : ¬ Sphere.unknot.IsRelativeGrading grade 0 := fun h => by
  simpa using (sub_unknot h (Sphere.unknot.componentOfW (0 : Fin 2))).2

/-- Constants are no relative Maslov grading of the diagram of the unknot. -/
theorem not_isRelativeGrading_zero_left :
    ¬ Sphere.unknot.IsRelativeGrading 0 fun x _ => (grade x : ℚ) := fun h => by
  simpa using (sub_unknot h (Sphere.unknot.componentOfW (0 : Fin 2))).1

/-- Relative gradings can be shifted by constants. -/
theorem isRelativeGrading_add {D : LinkDiagram} {M : D.Generator → ℤ}
    {A : D.Generator → D.Component → ℚ} (h : D.IsRelativeGrading M A) (m : ℤ)
    (a : D.Component → ℚ) :
    D.IsRelativeGrading (fun x => M x + m) fun x => A x + a where
  maslov_sub x y n hn := by rw [add_sub_add_right_eq_sub, h.maslov_sub x y n hn]
  alexander_sub x y φ nw nz hw hz κ := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, h.alexander_sub x y φ nw nz hw hz κ]

/-- On a set of generators joined by classes with an index and multiplicities, two relative gradings
differ by constants. -/
theorem sub_eq_sub {D : LinkDiagram} {M M' : D.Generator → ℤ} {A A' : D.Generator → D.Component → ℚ}
    (h : D.IsRelativeGrading M A) (h' : D.IsRelativeGrading M' A') {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) {μ : ℤ} {nw nz : Fin D.k → ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hw : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i))
    (hz : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.z j) φ (nz j)) :
    M x - M' x = M y - M' y ∧ A x - A' x = A y - A' y := by
  refine ⟨?_, funext fun κ => ?_⟩
  · have e := (h.maslov_sub x y _ ⟨φ, μ, nw, hμ, hw, rfl⟩).trans
      (h'.maslov_sub x y _ ⟨φ, μ, nw, hμ, hw, rfl⟩).symm
    linarith
  · have e := (h.alexander_sub x y φ nw nz hw hz κ).trans (h'.alexander_sub x y φ nw nz hw hz κ).symm
    simp only [Pi.sub_apply]
    linarith

/-- The normalised gradings of the link Floer complex of a diagram, in which the points `w i` and
`z i` lie on the component `comp i`, are relative gradings. -/
theorem isRelativeGrading_of_isGrading {D : LinkDiagram}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} {r : ℕ}
    {comp : Fin D.k → Fin r} {M : D.Generator → ℤ} {A : D.Generator → Fin r → ℚ}
    (h : IsGrading (range ∘ D.lower) (range ∘ D.upper) D.w D.z J comp M A) (e : D.Component ≃ Fin r)
    (hw : ∀ i, e (D.componentOfW i) = comp i) (hz : ∀ i, e (D.componentOfZ i) = comp i) :
    D.IsRelativeGrading M fun x κ => A x (e κ) where
  maslov_sub := by
    rintro x y m ⟨φ, μ, nw, hμ, hnw, rfl⟩
    exact h.1 x y φ μ nw hμ hnw
  alexander_sub x y φ nw nz hnw hnz κ := by
    rw [h.2.1 x y φ (e κ) nw nz (fun i _ => hnw i) fun i _ => hnz i]
    have h1 : ∀ i, D.componentOfW i = κ ↔ comp i = e κ := fun i => by
      rw [← hw, e.apply_eq_iff_eq]
    have h2 : ∀ i, D.componentOfZ i = κ ↔ comp i = e κ := fun i => by
      rw [← hz, e.apply_eq_iff_eq]
    unfold LinkDiagram.alexanderDifference HeegaardFloer.alexanderDifference
    simp only [h1, h2]
    push_cast
    exact Finset.sum_sub_distrib _ _

/-! ### The filtered type -/

/-- The differential of the minus complex of the two great circles with the basepoints `i / 2` and
`-2 i`, for the complex structure. -/
noncomputable abbrev sphereDifferential :=
  minusDifferential (range ∘ diagram.lower) (range ∘ diagram.upper) diagram.w
    (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d))

/-- The differential in terms of monomials. -/
theorem sphereDifferential_minus : sphereDifferential (Finsupp.single minus 1) =
    Finsupp.single plus (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1) +
      Finsupp.single plus (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1) :=
  Sphere.minusDifferential_minus.trans (Finsupp.single_add _ _ _)

/-- Every multiple of the generator `1` is a cycle. -/
theorem sphereDifferential_single_plus (p : MvPolynomial (Fin diagram.k) (ZMod 2)) :
    sphereDifferential (Finsupp.single plus p) = 0 := by
  have h := map_smul sphereDifferential p (Finsupp.single plus 1)
  rwa [Sphere.minusDifferential_plus, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- The differential has square zero. -/
theorem sphereDifferential_comp : sphereDifferential ∘ₗ sphereDifferential = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rcases generator_cases x with rfl | rfl
  · exact (congrArg sphereDifferential (sphereDifferential_single_plus 1)).trans (map_zero _)
  · exact (congrArg sphereDifferential Sphere.minusDifferential_minus).trans
      (sphereDifferential_single_plus _)

/-- Two generators, of which the second has `(U₀ + U₁)` times the first as its differential, make a
filtered complex when the second lies one below the first in both gradings. -/
theorem isFilteredComplex_pair {G ι : Type*} [Finite G] [DecidableEq ι] {comp : Fin 2 → ι}
    (hc : ∀ i κ, comp i = κ) {p m : G} (hG : ∀ x, x = p ∨ x = m) {M : G → ℤ} (hM : M m = M p - 1)
    {d : (G →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 2) (ZMod 2))} (hp : d (Finsupp.single p 1) = 0)
    (hm : d (Finsupp.single m 1) =
      Finsupp.single p (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1) +
        Finsupp.single p (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1))
    (hd : d ∘ₗ d = 0) :
    Grid.IsFilteredComplex (fun i => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp fun x _ => (M x : ℚ)) d := by
  refine FreeComplexModel.isFilteredComplex comp d (fun x => ?_) (fun x => ?_) hd
  · rcases hG x with rfl | rfl
    · exact hp.symm ▸ zero_mem _
    · rw [hm]
      refine add_mem ?_ ?_ <;> rw [LinkComplexSanity.single_monomial_mem_maslovPiece_iff] <;>
        simp [hM] <;> ring
  · rcases hG x with rfl | rfl
    · exact hp.symm ▸ zero_mem _
    · rw [hm]
      refine add_mem ?_ ?_ <;> rw [LinkComplexSanity.single_monomial_mem_alexanderLevel_iff] <;>
        intro κ <;> rw [Finset.filter_true_of_mem fun _ _ => hc _ _] <;> simp [hM]

/-- The diagram has two generators. -/
theorem finite_generator : Finite diagram.Generator :=
  Finite.of_surjective ![plus, minus] fun x => by
    rcases generator_cases x with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- With the relative gradings of the diagram of the unknot the minus complex is a filtered
complex. -/
theorem isFilteredComplex_unknot : Grid.IsFilteredComplex
    (open Classical in fun i => Pi.single (Sphere.unknot.componentOfW i) (1 : ℚ))
    (maslovPiece grade)
    (open Classical in alexanderLevel Sphere.unknot.componentOfW fun x _ => (grade x : ℚ))
    sphereDifferential := by
  classical
  have := finite_generator
  exact isFilteredComplex_pair (fun _ _ => Sphere.component_unknot_eq _ _) generator_cases
    (by rw [grade_plus, grade_minus]; rfl) (sphereDifferential_single_plus 1)
    sphereDifferential_minus sphereDifferential_comp

/-- Example. The complex of the diagram of the unknot, for the complex structure, has the type of
itself: in particular it has a type. -/
theorem haveSameType_unknot : HaveSameType Sphere.unknot Sphere.unknot
    (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d))
    (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d)) :=
  ⟨Equiv.refl _, Equiv.refl _, grade, fun x _ => grade x, grade, fun x _ => grade x, fun _ => rfl,
    isRelativeGrading_unknot, isRelativeGrading_unknot,
    FilteredHomotopySanity.refl_iff.2 isFilteredComplex_unknot⟩

/-- Links with one and with two components have no common type. -/
theorem not_haveSameType_unlink
    (J J' : ℝ → ∀ x : SymmetricProductSpace diagram.Surface diagram.d,
      TangentSpace 𝓘(ℝ, Fin diagram.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin diagram.d → ℂ) x) :
    ¬ HaveSameType Sphere.unknot Sphere.unlink J J' := by
  rintro ⟨-, e, -⟩
  have h := Nat.card_congr e
  rw [DiagramSanity.card_component_unknot, DiagramSanity.card_component_unlink] at h
  exact absurd h (by decide)

/-- Two generators, of which the second has `(U₀ + U₁)` times the first as its differential and lies
one below it in the Maslov grading: this complex is not equivalent to one without differential. -/
theorem not_equivalent_zero {G ι B : Type*} {p m : G} (hG : ∀ x, x = p ∨ x = m)
    {M : G → ℤ} (hM : M p - M m = 1)
    {d : (G →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 2) (ZMod 2))} (hp : d (Finsupp.single p 1) = 0)
    (hm : d (Finsupp.single m 1) = Finsupp.single p (MvPolynomial.X 0 + MvPolynomial.X 1))
    [AddCommGroup B] [Module (MvPolynomial (Fin 2) (ZMod 2)) B] {g : Fin 2 → ι → ℚ}
    {lA : (ι → ℚ) → Submodule (MvPolynomial (Fin 2) (ZMod 2)) (G →₀ MvPolynomial (Fin 2) (ZMod 2))}
    {gB : ℤ → AddSubgroup B} {lB : (ι → ℚ) → Submodule (MvPolynomial (Fin 2) (ZMod 2)) B} :
    ¬ FilteredHomotopyEquivalent g (maslovPiece M) lA d gB lB 0 := by
  rintro ⟨-, -, f, f', K, -, -, -, hK, -, -, -, -, -, hf, -, e, -⟩
  have hK0 : K (Finsupp.single p 1) = 0 := by
    have h := hK _ _ (LinkComplexSanity.single_one_mem_maslovPiece (l := 2) M p)
    rw [LinkComplexSanity.mem_maslovPiece_iff] at h
    ext x k
    rw [Finsupp.zero_apply, MvPolynomial.coeff_zero]
    by_contra hk
    have h1 := h x k (MvPolynomial.mem_support_iff.2 hk)
    rcases hG x with rfl | rfl <;> rw [Fin.sum_univ_two] at h1 <;> omega
  have hs : (Finsupp.single p (MvPolynomial.X 0 + MvPolynomial.X 1) :
      G →₀ MvPolynomial (Fin 2) (ZMod 2)) =
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) •
          Finsupp.single p 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hf0 : f (Finsupp.single p
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2))) = 0 := by
    rw [← hm]
    exact LinearMap.congr_fun hf (Finsupp.single m 1)
  have hd0 : d (Finsupp.single p
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2))) = 0 := by
    rw [hs, map_smul, hp, smul_zero]
  have hK1 : K (Finsupp.single p
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2))) = 0 := by
    rw [hs, map_smul, hK0, smul_zero]
  have h := LinearMap.congr_fun e (Finsupp.single p
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)))
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, hf0, hd0, hK1, map_zero, map_zero, map_zero, zero_add, zero_sub,
    LinearMap.id_apply, eq_comm, neg_eq_zero, Finsupp.single_eq_zero] at h
  have h' := congrArg (MvPolynomial.coeff (R := ZMod 2) (Finsupp.single (0 : Fin 2) 1)) h
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl,
    if_neg fun h0 => absurd (Finsupp.single_left_injective one_ne_zero h0) (by decide), add_zero,
    MvPolynomial.coeff_zero] at h'
  exact one_ne_zero h'

/-- The type depends on the discs: for the zero family, which is no path of almost complex
structures and for which no disc is counted, the complex of the diagram of the unknot has another
type. -/
theorem not_haveSameType_zero : ¬ HaveSameType Sphere.unknot Sphere.unknot
    (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d)) fun _ _ => 0 := by
  rintro ⟨ρ, e, M, A, M', A', -, hA, -, h⟩
  have : Nonempty (SymmetricProductSpace Sphere.unknot.Surface Sphere.unknot.d) := ⟨plus.1⟩
  rw [show minusDifferential (range ∘ Sphere.unknot.lower) (range ∘ Sphere.unknot.upper)
      (Sphere.unknot.w ∘ ρ) (fun _ _ => 0) = 0 from
    minusDifferential_eq_zero_of_not_isAlmostComplexPath
      (not_isAlmostComplexPath_zero diagram.d_pos) _] at h
  exact not_equivalent_zero (B := diagram.Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) generator_cases
    (sub_unknot hA (Sphere.unknot.componentOfW (0 : Fin 2))).1 Sphere.minusDifferential_plus
    Sphere.minusDifferential_minus h

end Published2.LinkFloer.GradingSanity
