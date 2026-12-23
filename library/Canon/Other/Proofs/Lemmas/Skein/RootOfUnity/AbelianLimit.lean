import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.LinkAnalytic
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.BesideFunctional
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowLimit

/-!
# The limit of the abelian functionals along a line of parameters

The value of a framed link in space beside another, coloured by typical modules, is analytic in
the parameters. If on some line of parameters it is not zero near a point and has there the
abelian shadows of the parameters, a non-zero functional has the shadow of that point.

## Main definitions

* `Canon.Skein.meridianValue`: the value `exp (π i α)` of an abelian shadow at a meridian.

## Main results

* `Canon.Skein.exists_meridianValue_eq`
* `Canon.Skein.disjoint_image_toFramedLink`
* `Canon.Skein.exists_hasShadow_of_line`
-/

noncomputable section

open Filter Complex
open scoped Manifold ContDiff Real Topology

namespace Canon.Skein

open SpaceBracket FrameParity WritheForm UnrolledWeightModule

/-- The value at a meridian of the shadow of a component with parameter `α`. -/
def meridianValue (α : ℂ) : ℂˣ := Units.mk0 (exp (π * I * α)) (exp_ne_zero _)

@[simp]
lemma coe_meridianValue (α : ℂ) : (meridianValue α : ℂ) = exp (π * I * α) := rfl

/-- The values other than `1` and `-1` come from parameters that are not integers. -/
lemma exists_meridianValue_eq {t : ℂˣ} (ht : t ≠ 1 ∧ t ≠ -1) :
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ meridianValue α = t := by
  refine ⟨log t / (π * I), fun n hn => ?_, Units.ext ?_⟩
  · have he : (t : ℂ) = (-1) ^ n := by
      rw [← exp_log t.ne_zero, (div_eq_iff (by simp [Real.pi_ne_zero])).1 hn,
        exp_int_mul, exp_pi_mul_I]
    rcases Int.even_or_odd n with h | h
    · exact ht.1 (Units.ext (by rw [he, h.neg_one_zpow]; rfl))
    · exact ht.2 (Units.ext (by rw [he, h.neg_one_zpow]; simp))
  · rw [coe_meridianValue, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), exp_log t.ne_zero]

/-- A framed link in space misses the complement of its curves. -/
lemma disjoint_image_toFramedLink (P : SpatialFramedLink)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (hU : (U : Set (EuclideanSpace ℝ (Fin 3))) ⊆ P.toLink.complement) :
    Disjoint P.toFramedLink.image (U : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨p, hp, rfl⟩ hx
  obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.1 hp
  exact hU hx (Set.mem_iUnion.2 ⟨i, u, rfl⟩)

variable {r : ℕ} [r.AtLeastTwo]

/-- **The shadow at an end of a line of parameters.** A value not vanishing near the end of a line
of parameters, read beside a link on whose complement it is a functional with the abelian shadows,
gives a non-zero functional with the abelian shadow at the end. -/
theorem exists_hasShadow_of_line {N : ℕ} {A : ℂˣ} {η : ℂˣ} (P : SpatialFramedLink)
    (hP : IsOpen P.toLink.complement) (hpos : 0 < P.numComponents)
    (x : (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
    {α β : Fin P.numComponents → ℂ} (hα : ∀ i, ∀ n : ℤ, α i ≠ n)
    {φ : (Fin P.numComponents → ℂ) → SkeinModule ((standardOrientation 3).restrict
      (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
      ℂ A →ₗ[ℂ] ℂ}
    (hφ : ∀ γ L, φ γ (SkeinModule.mk _ ℂ A L) =
      UnrolledWeightModule.linkValue r γ η
      (toSpatial (besideLink P.toFramedLink (disjoint_image_toFramedLink P _ subset_rfl) L))
      (besideColouring (Sum.inr ()) P.toFramedLink (fun i => Sum.inl i)
        (disjoint_image_toFramedLink P _ subset_rfl) L))
    (hne : ∃ v, ∀ᶠ s in 𝓝[≠] (0 : ℂ), φ (fun i => α i + s * (β i - α i)) v ≠ 0)
    (hE : ∀ γ : Fin P.numComponents → ℂ, (∀ i, ∀ n : ℤ, γ i ≠ n) →
      HasShadow N (x₀ := x) (P.toLink.abelianCharacter (fun i => meridianValue (γ i)) x) (φ γ)) :
    ∃ ψ : SkeinModule ((standardOrientation 3).restrict
        (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
        ℂ A →ₗ[ℂ] ℂ,
      ψ ≠ 0 ∧
        HasShadow N (x₀ := x) (P.toLink.abelianCharacter (fun i => meridianValue (α i)) x) ψ := by
  let line : ℂ → Fin P.numComponents → ℂ := fun s i => α i + s * (β i - α i)
  have hline : ∀ i, AnalyticAt ℂ (fun s => line s i) 0 := fun i =>
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hline0 : ∀ i, line 0 i = α i := fun i => by simp [line]
  have hmk : ∀ L, AnalyticAt ℂ (fun s => φ (line s) (SkeinModule.mk _ ℂ A L)) 0 := fun L => by
    simp only [hφ]
    refine analyticAt_linkValue hline (fun i n => by rw [hline0]; exact hα i n) _
      (j := Fin.castAdd L.numComponents (⟨0, hpos⟩ : Fin P.numComponents)) (i := ⟨0, hpos⟩) ?_
    exact Fin.append_left _ _ _
  have hΦ : ∀ v, AnalyticAt ℂ (fun s => φ (line s) v) 0 := fun v => by
    induction v using SkeinModule.induction_on with
    | h0 => simpa using analyticAt_const
    | hmk c L =>
      simp only [map_smul, smul_eq_mul]
      exact analyticAt_const.mul (hmk L)
    | hadd u w hu hw =>
      simp only [map_add]
      exact hu.add hw
  have hnot : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, ∀ n : ℤ, line s i ≠ n := by
    refine Filter.eventually_all.2 fun i => ?_
    have hopen : IsOpen (Set.range ((↑) : ℤ → ℂ))ᶜ :=
      Complex.isClosedEmbedding_intCast.isClosed_range.isOpen_compl
    filter_upwards [(hline i).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds fun ⟨n, hn⟩ => hα i n ((hline0 i).symm.trans hn.symm))] with s hs
    exact fun n hn => hs ⟨n, hn.symm⟩
  obtain ⟨v, hv⟩ := hne
  have hcont : ∀ i, ContinuousAt (fun s => (meridianValue (line s i) : ℂ)) 0 := fun i =>
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (hline i).continuousAt)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_hasShadowAlong_of_analyticFamily
    (f := (id : (⟨P.toLink.complement, hP⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) → _)) hΦ
    ⟨v, fun h0 => ((hv.and (h0.filter_mono nhdsWithin_le_nhds)).exists).elim fun s hs =>
      hs.1 hs.2⟩
    (χ := fun s => P.toLink.abelianCharacter (fun i => meridianValue (line s i)) x)
    (fun g => P.toLink.continuousAt_abelianCharacter hcont x g)
    (eventually_nhdsWithin_of_eventually_nhds (hnot.mono fun s hs => hE _ hs))
  refine ⟨ψ, hψ, ?_⟩
  simp only [hline0] at hψ'
  exact hψ'

end Canon.Skein

end
