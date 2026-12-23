/-
Tests for twisted characters of surfaces.
-/
import Canon.Published2.TwistedCharacter
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Skein.BarrettCurve
import Canon.Lemmas.Skein.TraceHomCurve
import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Skein.TwistedTraceHom

/-!
# Tests for twisted characters

* Two pairs have the same class exactly when they are related by a twist, an equivalence relation,
  and every twisted character is the class of a pair.
* Values: the trace map is `(-1) ^ σ(K) χ(K)`, as for the twisted trace homomorphism of the skein
  algebra, and the trace is its opposite. On a circle around a point the trace is `2`.
* On the punctured plane the trivial character has different classes with the two spin structures,
  and the classes of a pair and of its twist agree.
-/

namespace Published2.TwistedCharacter.Sanity

open scoped Manifold ContDiff
open CharacterVariety Manifold Manifold.PuncturedTangentBundle

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- Two pairs have the same class exactly when they are related by a twist. -/
theorem ofPair_eq_ofPair_iff
    {p q : characterSet (FundamentalGroup S (proj v₀)) × Surface.SpinStructureB I S v₀} :
    ofPair p.1 p.2 = ofPair q.1 q.2 ↔ AreTwistRelated p q := by
  constructor
  · intro h
    obtain ⟨α, h₁, h₂⟩ := Quotient.exact h
    exact ⟨α, h₂, fun g => by rw [h₁]; rfl⟩
  · rintro ⟨α, h₁, h₂⟩
    exact Quotient.sound ⟨α, Surface.SpinStructureB.ext (MonoidHom.ext h₂), h₁⟩

/-- Being related by a twist is an equivalence relation. -/
theorem equivalence_areTwistRelated :
    Equivalence (AreTwistRelated (I := I) (S := S) (v₀ := v₀)) where
  refl _ := ofPair_eq_ofPair_iff.1 rfl
  symm h := ofPair_eq_ofPair_iff.1 (ofPair_eq_ofPair_iff.2 h).symm
  trans h h' := ofPair_eq_ofPair_iff.1
    ((ofPair_eq_ofPair_iff.2 h).trans (ofPair_eq_ofPair_iff.2 h'))

/-- Every twisted character is the class of a pair. -/
theorem exists_eq_ofPair (r : Skein.TwistedCharacterVariety I S v₀) : ∃ χ σ, r = ofPair χ σ := by
  induction r using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2, rfl⟩

/-- The trace map of the class of a pair `(χ, σ)` has the value `(-1) ^ σ(K) χ(K)`. -/
theorem traceMap_ofPair (χ : characterSet (FundamentalGroup S (proj v₀)))
    (σ : Surface.SpinStructureB I S v₀) (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    traceMap (ofPair χ σ) g =
      ((σ.toMonoidHom g : ℤ) : ℂ) * traceFunction (FundamentalGroup.map proj v₀ g) χ :=
  neg_neg _

/-- The trace is the opposite of the trace map. -/
theorem curveTrace_eq_neg_traceMap (r : Skein.TwistedCharacterVariety I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : curveTrace r g = -traceMap r g :=
  (neg_neg _).symm

/-- On a circle of tangent vectors at one point, which is homotopic to the velocity vectors of a
small circle around the point, the trace of every twisted character is `2`. -/
theorem curveTrace_of_representsLoop_fibreCircle (r : Skein.TwistedCharacterVariety I S v₀)
    {v : PuncturedTangentBundle I S} {e : TangentSpace I v.1.1}
    {h : LinearIndependent ℝ ![v.1.2, e]} {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (Surface.fibreCircle v e h)) : curveTrace r g = 2 := by
  obtain ⟨χ, σ, rfl⟩ := exists_eq_ofPair r
  obtain ⟨_, ρ, rfl⟩ := χ
  rw [curveTrace_eq_neg_traceMap, traceMap_ofPair,
    Surface.map_proj_eq_one_of_representsLoop_fibreCircle hg,
    show σ.toMonoidHom g = -1 from σ.2 v e h g hg]
  change -(_ * Matrix.trace (ρ 1).1) = 2
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  norm_num

end Pairs

/-- **The trace map of the skein algebra.** The twisted trace homomorphism of a twisted character
`r`, from the skein algebra at `A = 1` to `ℂ`, has the value `traceMap r` on the class of a simple
closed curve with vertical framing. -/
theorem apply_curveClass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] [ConnectedSpace S] {o : Manifold.Orientation I S}
    {v₀ : PuncturedTangentBundle I S} {r : Skein.TwistedCharacterVariety I S v₀}
    {T : Skein.SkeinAlgebra o ℂ 1 →ₐ[ℂ] ℂ} (hT : Skein.IsTwistedTraceHom o r T) {K : C(Circle, S)}
    (hinj : Function.Injective K)
    (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (K z)) {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift K hK hreg)) :
    T (Skein.curveClass o ℂ 1 (Set.range K)) = traceMap r g := by
  obtain ⟨ρ, ξ, B, rfl, hB, rfl⟩ := hT
  have hγ : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.map (proj (I := I) (M := S)) v₀ g) K := hg.map proj
  rw [AlgHom.comp_apply, hB.apply_curveClass hinj hK hreg hint hg, map_smul,
    Skein.SkeinAlgebra.traceHom_curveClass Fact.out o (proj v₀) ρ K hinj hK hreg hint hγ,
    smul_eq_mul, neg_mul_neg]
  exact (traceMap_ofPair ⟨character ρ, Set.mem_range_self ρ⟩ ξ g).symm

section PuncturedPlane

attribute [local instance] Complex.finrank_real_complex_fact connectedSpace_units_complex

/-- On the punctured plane there are two spin structures which give different classes with the
trivial character, and a twist of the trivial character has the class of the trivial character with
the other spin structure. -/
theorem exists_ofPair_units :
    ∃ (χ χ' : characterSet (FundamentalGroup ℂˣ (proj unitsBase)))
      (σ τ : Surface.SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase),
      ofPair χ σ ≠ ofPair χ τ ∧ ofPair χ' τ = ofPair χ σ := by
  obtain ⟨g, hg⟩ := exists_windingSign_unitsDirection_map_proj
  let α := FundamentalGroup.windingSign unitsDirection (proj unitsBase)
  let χ : characterSet (FundamentalGroup ℂˣ (proj unitsBase)) := ⟨character 1, Set.mem_range_self 1⟩
  let σ : Surface.SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase :=
    ⟨FundamentalGroup.windingSign (direction 𝓘(ℝ, ℂ) ℂˣ) unitsBase,
      fun _ _ _ _ h => Surface.windingSign_direction_of_representsLoop_fibreCircle h,
      Surface.isOrientable_of_hasGlobalChart 𝓘(ℝ, ℂ) ℂˣ⟩
  let χ' : characterSet (FundamentalGroup ℂˣ (proj unitsBase)) :=
    ⟨_, signTwist_mem_characterSet α χ.2⟩
  refine ⟨χ, χ', σ, σ.twist α, fun h => ?_, (ofPair_eq_ofPair_iff (p := (χ, σ))
    (q := (χ', σ.twist α)).2 ⟨α, fun _ => rfl, fun _ => rfl⟩).symm⟩
  have h₁ := congrArg (traceMap · g) h
  have h₂ : traceFunction (FundamentalGroup.map proj unitsBase g) χ = 2 := by
    change Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  have h₃ : (σ.twist α).toMonoidHom g = -σ.toMonoidHom g := by
    change σ.toMonoidHom g * α (FundamentalGroup.map proj unitsBase g) = _
    rw [hg, mul_neg_one]
  simp only [traceMap_ofPair, h₂, h₃] at h₁
  rcases Int.units_eq_one_or (σ.toMonoidHom g) with h | h <;> rw [h] at h₁ <;> norm_num at h₁

end PuncturedPlane

end Published2.TwistedCharacter.Sanity
