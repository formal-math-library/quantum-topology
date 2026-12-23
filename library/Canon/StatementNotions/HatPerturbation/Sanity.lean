/-
Tests of small perturbations for the hat complex.
-/
import Canon.StatementNotions.HatPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.MovingTorus
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Witness
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.StatementNotions.HatPerturbation.PlaneDiscs

/-!
# Tests for `StatementNotions.IsHatPerturbation`

* Choices that regular ones join are a small perturbation for the hat complex.  On a diagram that is
  only weakly admissible no choices are joined, but those of every vertex of the hat flavour are a
  small perturbation of themselves for the hat complex.
* On the torus of the three-sphere the complex structure moves, to one for which the identity of the
  embedded surface is not holomorphic.
* A perturbation ends at a nearly symmetric path for the same embedded diagram, and at both ends the
  discs that count are cut out transversally.  None leads to the path of zero maps or between
  diagrams that differ in the basepoint.
* Three discs of the plane are not cut out transversally: a bigon that misses the basepoint and a
  constant disc count, and a bigon that meets the basepoint does not.
-/

namespace StatementNotions.HatPerturbationSanity

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

section General

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- Choices that regular ones join are a small perturbation for the hat complex. -/
theorem isHatPerturbation_of_joined (h : AreJoinedByRegularChoices s D J D' J') :
    IsHatPerturbation s D J D' J' := by
  obtain ⟨-, E, K, h, F, h0, h1, H, -, hj, hJ⟩ := h
  exact ⟨E, K, h, F, h0, h1, fun t ht => ⟨(H t ht).1, (H t ht).2.1,
    fun x hx y hy φ μ hμ hφ _ => (H t ht).2.2 x hx y hy φ μ hμ hφ⟩, hj, hJ⟩

/-- **The choices of every vertex of the hat flavour are a small perturbation of themselves** for
the hat complex. -/
theorem isHatPerturbation_self (n : FloerVertex X Flavour.hat s) :
    IsHatPerturbation s n.diagram n.path n.diagram n.path := by
  refine ⟨fun _ => n.diagram, fun _ => n.path, fun _ => Homeomorph.refl _,
    fun _ => id, rfl, rfl, fun t _ => ⟨⟨⟨rfl, Set.image_id _, Set.image_id _, rfl, ?_, ?_, rfl⟩,
      fun x => ?_, Set.image_id _, rfl, fun p v w => ?_⟩, n.mem_generic.1, ?_⟩,
    ⟨fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ, fun p _ z _ v => ?_, ?_⟩,
    ⟨fun p => n.path p.2, fun p _ z _ v => ?_, ?_⟩⟩
  · simp only [Diffeomorph.coe_refl, Set.image_id]
  · simp only [Diffeomorph.coe_refl, Set.image_id]
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, rfl⟩
  · erw [mfderiv_id]
    rfl
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ - - - -
    exact n.mem_generic.2.2 ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ φ
  · erw [mfderiv_id]
    rfl
  · exact (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn
  · erw [mfderiv_id]
    rfl
  · exact n.mem_generic.1.1.2.comp (((contDiff_snd (E := ℝ) (F := ℝ)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ h => ⟨h.1.2, trivial⟩

/-- Weak admissibility is enough for the hat complex, and not for the other flavours. -/
theorem exists_isHatPerturbation_not_areJoinedByRegularChoices :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.hat s),
      IsHatPerturbation s n.diagram n.path n.diagram n.path ∧
        ¬ AreJoinedByRegularChoices s n.diagram n.path n.diagram n.path :=
  ⟨_, _, FloerTheory.SphereCircleVertex.radialVertex, isHatPerturbation_self _,
    fun h => FloerTheory.SphereCircleVertex.not_isAdmissibleFor_minus h.1⟩

/-- A small perturbation ends at a nearly symmetric path for the same embedded diagram. -/
theorem last_choices (H : IsHatPerturbation s D J D' J') :
    (∃ h F, AgreeUpToStructure D D' h F) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' := by
  obtain ⟨E, K, h, F, -, h1, H, -⟩ := H
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
  obtain rfl := eq_of_heq h1
  obtain ⟨ha, hs, -⟩ := H 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨⟨_, _, ha⟩, hs⟩

/-- **Both ends are regular choices**: the discs that the hat complex and its continuation maps
count, those of index one or zero that miss the basepoint, are cut out transversally there. -/
theorem isTransverseClass_of_isHatPerturbation (H : IsHatPerturbation s D J D' J')
    {C : (C : AnalyticDiagram X.orientation) × C.StructurePath} (hC : C = ⟨D, J⟩ ∨ C = ⟨D', J'⟩)
    (x y : C.1.spinGenerators s)
    (φ : WhitneyClass (torus (Set.range ∘ C.1.lower)) (torus (Set.range ∘ C.1.upper)) x.1 y.1)
    (hφ : IsMaslovIndex _ _ φ 0 ∨ IsMaslovIndex _ _ φ 1)
    (hz : IsClassMultiplicity _ _ C.1.basepoint φ 0) :
    IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk _ _ C.2 φ := by
  obtain ⟨E, K, h, F, h0, h1, H, -⟩ := H
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, C = ⟨E t, K t⟩ :=
    hC.elim (fun hC => ⟨0, ⟨le_rfl, zero_le_one⟩, hC.trans h0.symm⟩)
      fun hC => ⟨1, ⟨zero_le_one, le_rfl⟩, hC.trans h1.symm⟩
  have key : ∀ μ ≤ (1 : ℤ), IsMaslovIndex _ _ φ μ →
      IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk _ _ (K t) φ := fun μ hμ h' =>
    (H t ht).2.2 _ ⟨x, x.2, rfl⟩ _ ⟨y, y.2, rfl⟩ φ μ hμ h' ⟨_, ⟨x, x.2, rfl⟩, _, ⟨y, y.2, rfl⟩, φ,
      hφ, hz, fun p hp m n hm hn => by
        simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hp
        exact (DiagramClasses.hasClassMultiplicity_unique (fun k => (hp k).1) (fun k => (hp k).2) hm
          hn).le⟩
  exact hφ.elim (key 0 zero_le_one) (key 1 le_rfl)

/-- Non-example: the path of zero maps is no choice. -/
theorem not_isHatPerturbation_zero (hg : 0 < D'.genus) :
    ¬ IsHatPerturbation s D J D' fun _ _ => 0 := fun H => by
  obtain ⟨-, ⟨h, -⟩, -⟩ := last_choices H
  have hn : Nonempty (Fin (D'.genus + 1 - 1)) := ⟨⟨0, hg⟩⟩
  have h1 := h 0 ⟨le_rfl, zero_le_one⟩ (SymmetricProductSpace.mk fun _ => D'.basepoint)
    (fun _ => (1 : ℂ))
  have h2 := congrFun (show (0 : Fin (D'.genus + 1 - 1) → ℂ) = -fun _ => (1 : ℂ) from h1) hn.some
  simp at h2

end General

open ConjugateTorus (cliffordSphere) in
/-- Non-example: diagrams of the three-sphere that differ in the basepoint alone. -/
theorem exists_not_isHatPerturbation_basepoint :
    ∃ D D' : AnalyticDiagram cliffordSphere.orientation,
      ∀ s J J', ¬ IsHatPerturbation (X := cliffordSphere) s D J D' J' := by
  obtain ⟨D, D', h, -, -, -, -, hc, -, -, hne⟩ := exists_diagrams_ne_basepoint
  refine ⟨D, D', fun s J J' H => hne ?_⟩
  obtain ⟨⟨k, F, hk, -⟩, -⟩ := last_choices (X := cliffordSphere) H
  rw [← hk.2.2.2.2.2.2]
  exact D'.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hc D.basepoint).trans (congrFun hk.2.2.2.1 D.basepoint).symm)

open FurtherTheory.MovingTorus in
open StabilisationExample (baseSphere) in
/-- **The complex structure moves**: on the torus of the three-sphere it goes along a path to one
for which the identity of the embedded surface is not holomorphic. -/
theorem exists_isHatPerturbation_not_holomorphic
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (D D' : AnalyticDiagram baseSphere.orientation) (J : D.StructurePath)
      (J' : D'.StructurePath), IsHatPerturbation (X := baseSphere) s D J D' J' ∧
        ∀ h : D.Surface ≃ₜ D'.Surface,
          IsImageDiagram (X := baseSphere) (X' := baseSphere)
            (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) D D' h →
          ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  refine ⟨record 0, record 1, recordPath 0, recordPath 1,
    isHatPerturbation_of_joined (areJoinedByRegularChoices_record s 1), fun h hh => ?_⟩
  obtain rfl : h = (FloerTheory.TorusTwist.twistDiffeo 1).symm.toHomeomorph :=
    Homeomorph.ext fun p => (record 1).isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hh.2.2.2.1 p).trans
        (congrFun (agreeUpToStructure_record 1).1.2.2.2.1 p).symm)
  exact FloerTheory.TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)

/-! ### Discs of the plane -/

section Plane

open PlaneDiscs FloerTheory.StripExamples FurtherTheory.RationalAxis

/-- The multiplicities of a class are not greater than themselves. -/
theorem le_of_isClassMultiplicity {a b : Fin 1 → Set ℂ} {x y : SymmetricProductSpace ℂ 1}
    (φ : WhitneyClass (torus a) (torus b) x y) {p : ℂ} (hp : p ∉ ⋃ i, a i ∪ b i) {m n : ℤ}
    (hm : IsClassMultiplicity a b p φ m) (hn : IsClassMultiplicity a b p φ n) : m ≤ n := by
  simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hp
  exact (DiagramClasses.hasClassMultiplicity_unique (fun k => (hp k).1) (fun k => (hp k).2) hm
    hn).le

/-- **A disc that misses the basepoint counts**: between the circle and an axis with a spike the
bigon, which is not cut out transversally, with the basepoint outside. -/
theorem not_hasRegularHatDiscs_bigon :
    ¬ HasRegularHatDiscs spikedAxis arc (2 * Complex.I) corners symStructure := fun h => by
  obtain ⟨x, hx, y, hy, φ, hμ, -, h0, hφ⟩ := exists_bigon
  exact hφ (h x hx y hy φ 1 le_rfl hμ ⟨x, hx, y, hy, φ, Or.inr hμ, h0,
    fun _ hp _ _ => le_of_isClassMultiplicity φ hp⟩)

/-- **A disc that meets the basepoint does not count**: with the basepoint in the bigon, all the
discs that count are cut out transversally. -/
theorem hasRegularHatDiscs_bigon :
    HasRegularHatDiscs spikedAxis arc above corners symStructure := by
  rintro x hx y hy φ μ - - ⟨x', hx', y', hy', ψ, -, hz, hle⟩
  exact (isTransverseClass_or hx hy φ).resolve_right fun h =>
    absurd (hle above above_notMem 1 0 h hz) (by norm_num)

/-- **A constant disc counts**: at the crossing of the imaginary axis and the rational points of the
real axis it is not cut out transversally. -/
theorem not_hasRegularHatDiscs_constant :
    ¬ HasRegularHatDiscs rationalAxis imaginaryAxis (1 + Complex.I) {SymmetricProductSpace.mk 0}
      symStructure := fun h => by
  obtain ⟨φ, hμ, h0, hφ⟩ := exists_constant
  exact hφ (h _ rfl _ rfl φ 0 zero_le_one hμ ⟨_, rfl, _, rfl, φ, Or.inl hμ, h0,
    fun _ hp _ _ => le_of_isClassMultiplicity φ hp⟩)

end Plane

end StatementNotions.HatPerturbationSanity
