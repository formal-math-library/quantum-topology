/-
Tests for the count function of a Heegaard diagram.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Models.FloerAnalysis.NiceSphereBigon
import Canon.Published2.NiceDiagram.PolygonCounts

/-!
# Tests for the count function

Two great circles cut the sphere into four bigons. With basepoints in two of them the count function
for the complex structure is one for each of the other two bigons and zero for all other domains.
For a family of endomorphisms without holomorphic discs it is zero. The sum of the count function is
the coefficient of the hat differential.
-/

namespace Published2.NiceDiagram.Sanity

open Set Topology HeegaardFloer FloerAnalysis HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

section General

variable {D : PointedDiagram} {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} {x y : D.Generator}

/-- Property. Every class has a domain. -/
theorem exists_isDomain (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1) : ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := by
  classical
  let f : D.Surface → ℤ := fun p => if hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) then
    (DomainSanity.existsUnique_isClassMultiplicity hp φ).choose else 0
  refine ⟨f, fun p hp n => ?_⟩
  have h := (DomainSanity.existsUnique_isClassMultiplicity hp φ).choose_spec
  rw [show f p = _ from dif_pos hp]
  exact ⟨h.2 n, fun hn => hn ▸ h.1⟩

open Classical in
/-- **The differential.** Let the classes from `x` to `y` be determined by their domains. Then the
coefficient of `y` in the hat differential of `x` is the sum of the count function over the domains
of index one that avoid the basepoints. -/
theorem hatDifferential_apply
    {f : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → D.Surface → ℤ}
    (hf : ∀ φ ψ, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (f φ) ↔ ψ = φ) :
    D.hatDifferential J (Finsupp.single x 1) y =
      ∑ᶠ φ, if IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = 1) ∧
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ
        then countFunction (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 (f φ) else 0 := by
  have h (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
      (⋃ (ψ) (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (f φ)), unparametrizedModuli
        𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ) =
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ := by
    simp only [hf, iUnion_iUnion_eq_left]
  have hc (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
      countFunction (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 (f φ) =
        ((unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard : ZMod 2) :=
    (congrArg (fun s : Set _ => (s.ncard : ZMod 2)) (h φ)).trans rfl
  have hsum (i : Fintype D.Generator) (c : D.Generator → ZMod 2) :
      (∑ z, Finsupp.single z (c z) : D.Generator →₀ ZMod 2) y = c y := by
    have h1 : (∑ z, Finsupp.single z (c z) : D.Generator →₀ ZMod 2) y =
        ∑ z, Finsupp.single z (c z) y := map_sum (Finsupp.applyAddHom y) _ _
    rw [h1, Finset.sum_eq_single y]
    · exact Finsupp.single_eq_same
    · intro z _ hz
      rw [Finsupp.single_apply, if_neg hz]
    · exact fun hy => absurd (Finset.mem_univ y) hy
  have hfsum (hfin : Finite D.Generator) (c : D.Generator → ZMod 2) :
      (∑ᶠ z, Finsupp.single z (c z) : D.Generator →₀ ZMod 2) y = c y := by
    letI := Fintype.ofFinite D.Generator
    rw [finsum_eq_sum_of_fintype]
    exact hsum _ c
  have hgen : Finite D.Generator := by
    first
      | infer_instance
      | exact D.finite_generator
      | exact D.finite_generators
      | exact D.generator_finite
      | exact D.finite_generator.to_subtype
      | exact D.finite_generators.to_subtype
      | exact D.finite_inter.to_subtype
      | exact D.finite_torus_inter.to_subtype
      | exact finite_generator D
      | exact finite_generator
      | exact (show ∀ E : PointedDiagram, Finite E.Generator by
          rintro ⟨⟩
          first
            | infer_instance
            | assumption
            | exact Set.Finite.to_subtype (by assumption)) D
  have hsub (N : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → ZMod 2)
      (P : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → Prop) :
      ∑ᶠ φ : Subtype P, N φ.1 = ∑ᶠ φ, if P φ then N φ else 0 :=
    Eq.trans (finsum_subtype_eq_finsum_cond ..) (finsum_congr fun _ => finsum_eq_if)
  have hsub' := hsub fun φ => ((unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).ncard : ZMod 2)
  first
    | rw [PointedDiagram.hatDifferential, Finsupp.linearCombination_single, one_smul]
    | (rw [PointedDiagram.hatDifferential, Finsupp.sum_single_index, one_smul]
       rotate_left
       exact zero_smul _ _)
    | (refine Eq.trans (DFunLike.congr_fun (Finsupp.sum_single_index ?_) y)
         (Eq.trans (one_mul _) ?_)
       exact Finsupp.ext fun _ => zero_mul _)
  try
    have hi (z : D.Generator) (P : Prop) (b : ZMod 2) :
        (if P then Finsupp.single z b else 0) = Finsupp.single z (if P then b else 0) := by
      split_ifs <;> simp
    have hP (z : D.Generator) (P : Prop) (g : P → ZMod 2) :
        ∑ᶠ t : P, Finsupp.single z (g t) = Finsupp.single z (∑ᶠ t : P, g t) :=
      ((Finsupp.singleAddHom z).map_finsum_of_injective (Finsupp.single_injective z) g).symm
    have hcl (z : D.Generator)
        (g : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1 → ZMod 2) :
        ∑ᶠ φ, Finsupp.single z (g φ) = Finsupp.single z (∑ᶠ φ, g φ) :=
      ((Finsupp.singleAddHom z).map_finsum_of_injective (Finsupp.single_injective z) g).symm
    simp only [hi, hP, hcl, Finsupp.smul_single, smul_eq_mul, mul_one]
  first
    | refine finsum_congr fun φ => ?_
    | refine (hsub' _).trans (finsum_congr fun φ => ?_)
    | refine (finsum_mem_eq_finite_toFinset_sum _ _).symm.trans (finsum_congr fun φ => ?_)
    | (first
        | refine (hsum _ _).trans ?_
        | refine (hfsum hgen _).trans ?_
       first
        | refine finsum_congr fun φ => ?_
        | refine (hsub' _).trans (finsum_congr fun φ => ?_)
        | refine (finsum_mem_eq_finite_toFinset_sum _ _).symm.trans (finsum_congr fun φ => ?_))
  rw [hc φ]
  all_goals first
    | exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    | (try simp only [finsum_eq_if]
       split_ifs <;> first
         | rfl
         | (rename_i h1 h2; exact absurd h1 h2)
         | (rename_i h1 h2; exact absurd h2 h1)
         | (rename_i h1 h2; exact absurd (and_assoc.1 h1) h2)
         | (rename_i h1 h2; exact absurd (and_assoc.2 h2) h1)
         | (exfalso; tauto)
         | (simp_all <;> (rename_i h1 h2; exact (h2 h1.1 h1.2.1 h1.2.2).elim)))

end General

section Sphere

variable {p q : Fin 1 → OnePoint ℂ}

/-- The classes of discs of the two great circles between two points of the sphere. -/
abbrev Class (p q : Fin 1 → OnePoint ℂ) : Type :=
  WhitneyClass (torus realCircle) (torus SphereMaslov.unitCircle) (SymmetricProductSpace.mk p)
    (SymmetricProductSpace.mk q)

/-- The holomorphic discs in a class of discs of the two great circles, up to translation. -/
abbrev discs (ψ : Class p q) :=
  unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ)
    (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1)) (torus realCircle)
    (torus SphereMaslov.unitCircle) (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) ψ

/-- The moduli of a class of discs in the symmetric product are those of the class that corresponds
to it in the sphere. -/
theorem discs_classEquiv (ψ : WhitneyClass (torus.model qS realCircle)
    (torus.model qS SphereMaslov.unitCircle) p q) :
    discs (MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
        p q ψ : Class p q) =
      (fun O => ModuliTransport.compEquiv (ModuliTransport.realDiffeomorph
        (FirstPower.symmDiffeomorph (OnePoint ℂ))) '' O) ''
        unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
          (torus.model qS SphereMaslov.unitCircle) p q ψ := by
  refine ModuliTransport.unparametrizedModuli_eq_image (ModuliTransport.intertwines_smul_I _)
    (fun u => ComplexTransport.isWhitneyDisk_comp_iff _
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ u) fun u hu hu' => ?_
  exact (MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
      p q).apply_eq_iff_eq (x := Quot.mk _ ⟨u, hu⟩)

/-- Property. A class of index one with a disc is the class of a bigon. -/
theorem exists_eq_bigon {ψ : Class p q}
    (hμ : IsMaslovIndex realCircle SphereMaslov.unitCircle ψ 1) (hne : (discs ψ).Nonempty) :
    ∃ i, ∃ hi : IsWhitneyDisk (torus realCircle) (torus SphereMaslov.unitCircle)
      (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) (NiceSphere.bigonAt i),
      ψ = Quot.mk _ ⟨NiceSphere.bigonAt i, hi⟩ := by
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    p q).surjective ψ
  rw [discs_classEquiv, image_nonempty] at hne
  have hμ' := (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
    (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ ψ 1).1 hμ
  obtain ⟨v, hv, rfl, hvμ⟩ := hμ'
  by_contra hcon
  refine hne.ne_empty (unparametrizedModuli_eq_empty hv hvμ fun i hi heq => hcon ⟨i, ?_, ?_⟩)
  · exact (ComplexTransport.isWhitneyDisk_comp_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _).2 hi
  · rw [← heq]
    rfl

/-- Value. The class of a bigon has one disc. -/
theorem ncard_discs_bigon {i : Fin 4}
    (hi : IsWhitneyDisk (torus realCircle) (torus SphereMaslov.unitCircle)
      (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) (NiceSphere.bigonAt i)) :
    (discs (Quot.mk _ ⟨NiceSphere.bigonAt i, hi⟩ : Class p q)).ncard = 1 := by
  have hi' := (ComplexTransport.isWhitneyDisk_comp_iff
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    (x := p) (y := q) (bigon i)).1 hi
  have h := discs_classEquiv (Quot.mk _ ⟨bigon i, hi'⟩)
  rw [unparametrizedModuli_bigon hi', image_singleton] at h
  exact (congrArg ncard h).trans (ncard_singleton _)

/-- A class of discs between two crossings has four turns. They give its multiplicities in the four
regions, its index and its ends. -/
theorem exists_turns {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hp : p = pt a)
    (hq : q = pt b) (φ : Class p q) :
    ∃ n : Fin 4 → ℤ, b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) ∧
      (∀ μ, IsMaslovIndex realCircle SphereMaslov.unitCircle φ μ ↔ μ = ∑ i, n i) ∧
      ∀ j, ∀ r ∈ GreatCircles.sphereRegion j, ∀ m,
        IsClassMultiplicity realCircle SphereMaslov.unitCircle r φ m → m = n j := by
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    p q).surjective φ
  induction ψ using Quot.ind with
  | _ u =>
    choose n hn using fun i => SphereMaslov.exists_turns (im_regionPoint_ne_zero i)
      (norm_regionPoint_ne_one i) u.2
    refine ⟨n, sub_eq_two_mul_turns u.2 ha hb hp hq hn, fun μ => ?_, fun j r hr m hm => ?_⟩
    · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
        (FirstPower.symmDiffeomorph (OnePoint ℂ))
        (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ μ).trans
        (hasClassMaslovIndex_mk_iff u.2 hn μ)
    · obtain ⟨v, hv, rfl⟩ := hr
      exact eq_turns_of_hasClassMultiplicity u.2 hv.1 hv.2.1 hv.2.2 (hn j)
        ((ComplexTransport.hasClassMultiplicity_classEquiv_iff
          (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
          (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _ m).1 hm)

/-- The class of a bigon has its region as domain. -/
theorem isDomain_bigon {i : Fin 4}
    (hi : IsWhitneyDisk (torus realCircle) (torus SphereMaslov.unitCircle)
      (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) (NiceSphere.bigonAt i)) :
    p = pt (corner i) ∧ q = pt (-corner i) ∧
      IsDomain realCircle SphereMaslov.unitCircle
        (Quot.mk _ ⟨NiceSphere.bigonAt i, hi⟩ : Class p q)
        ((GreatCircles.sphereRegion i).indicator 1) := by
  have hp : p = pt (corner i) := FirstPower.mk_injective
    ((hi.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans
      ((NiceSphere.isWhitneyDisk_bigonAt i).1 ⟨-Complex.I, by simp⟩ rfl))
  have hq : q = pt (-corner i) := FirstPower.mk_injective
    ((hi.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans
      ((NiceSphere.isWhitneyDisk_bigonAt i).2.1 ⟨Complex.I, by simp⟩ rfl))
  subst hp hq
  exact ⟨rfl, rfl, NiceSphere.isDomain_bigonClass i⟩

end Sphere

section Congruence

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}

/-- Whether a function is a polygon domain does not depend on its values on the curves. -/
theorem isPolygonDomain_congr {n : ℕ} {x y : SymmetricProductSpace S d} {f g : S → ℤ}
    (h : ∀ p ∈ offCurves a b, f p = g p) (hf : IsPolygonDomain a b n x y f) :
    IsPolygonDomain a b n x y g := by
  have hset : {p ∈ offCurves a b | g p = 1} = {p ∈ offCurves a b | f p = 1} :=
    Set.ext fun p => and_congr_right fun hp => by rw [h p hp]
  have hm (p : S) (hp : IsCrossing a b p) : pointMeasureAt a b g p = pointMeasureAt a b f p := by
    rw [pointMeasureAt, pointMeasureAt, dif_pos hp, dif_pos hp]
    exact congrArg (· / 4) (Finset.sum_congr rfl fun j _ => congrArg Int.cast
      (h _ (DomainSanity.quadrantPoint_mem_offCurves (Classical.choose_spec hp) j)).symm)
  obtain ⟨⟨φ, hφ⟩, h01, hdisc, hcard, h34, hint⟩ := hf
  refine ⟨⟨φ, fun p hp n => (hφ p hp n).trans (by rw [h p hp])⟩, fun p hp => h p hp ▸ h01 p hp,
    hset ▸ hdisc, ?_, fun p hp => hm p hp ▸ h34 p hp, hset ▸ hint⟩
  rw [← hcard]
  congr 1
  exact Set.ext fun p => and_congr_right fun hp => by rw [hm p hp]

end Congruence

open Classical in
/-- The count function of the sphere with two great circles. -/
theorem countFunction_realCircle {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = SphereMaslov.unitCircle) {p q : Fin 1 → OnePoint ℂ} {a b : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hp : p = pt a) (hq : q = pt b)
    (φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q))
    (f : OnePoint ℂ → ℤ) (hf : IsDomain A B φ f) (hw : IsWFree A B SpherePair.basepoint φ)
    (hμ : IsMaslovIndex A B φ 1) :
    countFunction A B (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))
        (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) f =
      if ∃ n ∈ ({1, 2} : Set ℕ), IsEmptyPolygon A B SpherePair.basepoint n
        (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) f then 1 else 0 := by
  subst hA hB
  have hoff (j : Fin 4) {r : OnePoint ℂ} (hr : r ∈ GreatCircles.sphereRegion j) :
      r ∈ offCurves realCircle SphereMaslov.unitCircle := by
    rw [DomainSanity.offCurves_greatCircles, ← GreatCircles.iUnion_sphereRegion]
    exact mem_iUnion.2 ⟨j, hr⟩
  have hmark (j : Fin 4) : ((regionPoint j : ℂ) : OnePoint ℂ) ∈ GreatCircles.sphereRegion j :=
    ⟨_, ⟨im_regionPoint_ne_zero _, norm_regionPoint_ne_one _, sameRegion_regionPoint_iff.2 rfl⟩,
      rfl⟩
  -- the domain is given by its values in the four regions
  obtain ⟨n, hab, hi, hm⟩ := exists_turns ha hb hp hq φ
  have hn (j : Fin 4) {r : OnePoint ℂ} (hr : r ∈ GreatCircles.sphereRegion j) : f r = n j :=
    hm j r hr _ ((hf r (hoff j hr) _).2 rfl)
  have h0 : n 0 = 0 := (hm 0 _ (hmark 0) _ ((hw 0 0).2 rfl)).symm
  have h3 : n 3 = 0 := (hm 3 _ (hmark 3) _ ((hw 1 0).2 rfl)).symm
  have hsum : n 1 + n 2 = 1 := by
    have := (hi 1).1 hμ
    rw [Fin.sum_univ_four] at this
    omega
  -- a disc with this domain is that of a bigon
  have hdisc {ψ : Class p q} (hψ : IsDomain realCircle SphereMaslov.unitCircle ψ f)
      (hne : (discs ψ).Nonempty) : ∃ i, ∃ hi : IsWhitneyDisk (torus realCircle)
        (torus SphereMaslov.unitCircle) (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q)
        (NiceSphere.bigonAt i), ψ = Quot.mk _ ⟨NiceSphere.bigonAt i, hi⟩ := by
    obtain ⟨n', -, hi', hm'⟩ := exists_turns ha hb hp hq ψ
    refine exists_eq_bigon
      ((hi' 1).2 (((hi 1).1 hμ).trans (Finset.sum_congr rfl fun j _ => ?_))) hne
    exact (hn j (hmark j)).symm.trans (hm' j _ (hmark j) _ ((hψ _ (hoff j (hmark j)) _).2 rfl))
  split_ifs with hpoly
  · obtain ⟨m, -, hpoly, -⟩ := hpoly
    have h1 := hn 1 (hmark 1) ▸ hpoly.2.1 _ (hoff 1 (hmark 1))
    have h2 := hn 2 (hmark 2) ▸ hpoly.2.1 _ (hoff 2 (hmark 2))
    obtain ⟨i, hi12, hni⟩ : ∃ i, (i = 1 ∨ i = 2) ∧ ∀ j, n j = if j = i then 1 else 0 := by
      rcases h1 with h1 | h1
      · exact ⟨2, .inr rfl, fun j => by fin_cases j <;> simp [h0, h1, h3]; omega⟩
      · exact ⟨1, .inl rfl, fun j => by fin_cases j <;> simp [h0, h1, h3]; omega⟩
    have hends : a = 1 ∧ b = -1 := by
      have h : b - a = -2 := by
        rw [hab, h0, h3, show (0 + 0 - n 1 - n 2 : ℤ) = -1 by omega]
        norm_num
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | norm_num at h
    have hbig : IsWhitneyDisk (torus realCircle) (torus SphereMaslov.unitCircle)
        (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) (NiceSphere.bigonAt i) := by
      have hc : corner i = 1 := by rcases hi12 with rfl | rfl <;> rfl
      rw [hp, hq, hends.1, hends.2]
      have := NiceSphere.isWhitneyDisk_bigonAt i
      rw [hc] at this
      push_cast
      exact this
    have hdom := (isDomain_bigon hbig).2.2
    have hfi (r) (hr : r ∈ offCurves realCircle SphereMaslov.unitCircle) :
        (GreatCircles.sphereRegion i).indicator 1 r = f r := by
      rw [DomainSanity.offCurves_greatCircles, ← GreatCircles.iUnion_sphereRegion] at hr
      obtain ⟨j, hj⟩ := mem_iUnion.1 hr
      rw [hn j hj, hni]
      split_ifs with h
      · exact indicator_of_mem (h ▸ hj) _
      · exact indicator_of_notMem (disjoint_left.1 (GreatCircles.disjoint_sphereRegion h) hj) _
    have heq : (⋃ (ψ : Class p q) (_ : IsDomain realCircle SphereMaslov.unitCircle ψ f), discs ψ) =
        discs (Quot.mk _ ⟨NiceSphere.bigonAt i, hbig⟩ : Class p q) := by
      refine Subset.antisymm (iUnion₂_subset fun ψ hψ O hO => ?_)
        (subset_iUnion₂_of_subset _ (fun r hr m => (hdom r hr m).trans (by rw [hfi r hr]))
          subset_rfl)
      obtain ⟨k, hk, rfl⟩ := hdisc hψ ⟨O, hO⟩
      have hk' : k = i := by
        by_contra h
        have h1 := DomainSanity.isDomain_unique hψ (isDomain_bigon hk).2.2 _ (hoff k (hmark k))
        rw [hn k (hmark k), hni, if_neg h, indicator_of_mem (hmark k)] at h1
        exact zero_ne_one h1
      subst hk'
      exact hO
    refine (congrArg (fun s : Set _ => (s.ncard : ZMod 2)) heq).trans ?_
    rw [ncard_discs_bigon hbig, Nat.cast_one]
  · have heq : (⋃ (ψ : Class p q) (_ : IsDomain realCircle SphereMaslov.unitCircle ψ f), discs ψ) =
        ∅ := by
      refine eq_empty_of_forall_notMem fun O hO => hpoly ?_
      obtain ⟨ψ, hψ, hO⟩ := mem_iUnion₂.1 hO
      obtain ⟨k, hk, rfl⟩ := hdisc hψ ⟨O, hO⟩
      obtain ⟨rfl, rfl, hdom⟩ := isDomain_bigon hk
      exact ⟨1, by simp, isPolygonDomain_congr (DomainSanity.isDomain_unique hdom hψ)
        (NiceSphere.isEmptyPolygon_region k), _, hf, hw⟩
    refine (congrArg (fun s : Set _ => (s.ncard : ZMod 2)) heq).trans ?_
    rw [ncard_empty, Nat.cast_zero]

open Classical in
/-- **Example.** On the sphere with two great circles and basepoints in two of the four bigons the
count function for the complex structure is combinatorial: it is one on the empty embedded bigons
and squares and zero on the other domains of index one that avoid the basepoints. -/
theorem countFunction_greatCircles (x y : SpherePair.diagram.Generator)
    (φ : WhitneyClass (torus (range ∘ SpherePair.diagram.lower))
      (torus (range ∘ SpherePair.diagram.upper)) x.1 y.1) (f : SpherePair.diagram.Surface → ℤ)
    (hf : IsDomain (range ∘ SpherePair.diagram.lower) (range ∘ SpherePair.diagram.upper) φ f)
    (hw : IsWFree (range ∘ SpherePair.diagram.lower) (range ∘ SpherePair.diagram.upper)
      SpherePair.diagram.w φ)
    (hμ : IsMaslovIndex (range ∘ SpherePair.diagram.lower) (range ∘ SpherePair.diagram.upper) φ 1) :
    countFunction (range ∘ SpherePair.diagram.lower) (range ∘ SpherePair.diagram.upper)
        (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
          SpherePair.diagram.d)) x.1 y.1 f =
      if ∃ n ∈ ({1, 2} : Set ℕ), IsEmptyPolygon (range ∘ SpherePair.diagram.lower)
        (range ∘ SpherePair.diagram.upper) SpherePair.diagram.w n x.1 y.1 f then 1 else 0 := by
  rcases SpherePair.generator_cases x with rfl | rfl <;>
    rcases SpherePair.generator_cases y with rfl | rfl
  · exact countFunction_realCircle SpherePair.curves_eq.1 SpherePair.curves_eq.2 (.inl rfl)
      (.inl rfl) (by simp) (by simp) φ f hf hw hμ
  · exact countFunction_realCircle SpherePair.curves_eq.1 SpherePair.curves_eq.2 (.inl rfl)
      (.inr rfl) (by simp) (by simp) φ f hf hw hμ
  · exact countFunction_realCircle SpherePair.curves_eq.1 SpherePair.curves_eq.2 (.inr rfl)
      (.inl rfl) (by simp) (by simp) φ f hf hw hμ
  · exact countFunction_realCircle SpherePair.curves_eq.1 SpherePair.curves_eq.2 (.inr rfl)
      (.inr rfl) (by simp) (by simp) φ f hf hw hμ

/-- **Value.** The bigon from `1` to `-1` that avoids the basepoints has one disc. -/
theorem countFunction_bigon :
    countFunction realCircle SphereMaslov.unitCircle
      (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1)) SpherePair.plusPoint
      SpherePair.minusPoint ((GreatCircles.sphereRegion 1).indicator 1) = 1 := by
  classical
  have h := countFunction_realCircle rfl rfl (a := 1) (b := -1) (.inl rfl) (.inr rfl)
    (by simp [corner]) (by simp [corner])
    (NiceSphere.bigonClass 1) _ (NiceSphere.isDomain_bigonClass 1) NiceSphere.isWFree_bigonClass
    (NiceSphere.isMaslovIndex_bigonClass 1)
  rwa [if_pos ⟨1, by simp, NiceSphere.isEmptyPolygon_region 1, _, NiceSphere.isDomain_bigonClass 1,
    NiceSphere.isWFree_bigonClass⟩] at h

/-- **Non-example.** For a family of endomorphisms without holomorphic discs every domain has the
count zero. -/
theorem countFunction_zero (a b : Fin 1 → Set (OnePoint ℂ))
    (x y : SymmetricProductSpace (OnePoint ℂ) 1) (f : OnePoint ℂ → ℤ) :
    countFunction a b (fun _ _ => 0) x y f = 0 := by
  refine (congrArg (fun s : Set _ => (s.ncard : ZMod 2)) (eq_empty_of_forall_notMem fun O hO =>
    ?_)).trans (by rw [ncard_empty, Nat.cast_zero])
  obtain ⟨ψ, -, u, ⟨hJ, -⟩, -⟩ := mem_iUnion₂.1 hO
  have h0 : (0 : Fin 1 → ℂ) = -fun _ => 1 :=
    hJ.1 0 (by simp) SpherePair.plusPoint (fun _ => 1 : Fin 1 → ℂ)
  simpa using congrFun h0 0

end Published2.NiceDiagram.Sanity
