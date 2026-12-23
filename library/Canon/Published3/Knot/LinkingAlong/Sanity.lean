/-
Tests of `Published3.linkingHomAlong`: the values on loops traced by differentiable curves are the
linking numbers of Gauss; one circle of the Hopf link, mapped to the complement of the other one,
gives the value `-1`; the homomorphism is natural in the space and trivial along maps that can be
deformed to a constant map; for a component of a link it is the linking homomorphism of the
component.
-/
import Canon.Published3.Knot.LinkingAlong
import Canon.Published3.Knot.LinkingHom
import Canon.Knot.Standard

namespace Published3.LinkingAlongSanity

open scoped Manifold ContDiff unitInterval

variable {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
  (hp : Function.Periodic K (2 * Real.pi)) {X : Type*} [TopologicalSpace X]

/-- Value.  If the image of a loop of `X` is traced by a continuously differentiable closed curve
`γ`, the class of the loop goes to the linking number of `K` and `γ` given by the integral of Gauss.
-/
theorem linkingHomAlong_eq_lk (f : C(X, ↥(Set.range K)ᶜ)) {x : X} (ℓ : Path x x)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, K u ≠ γ t)
    (hℓ : ∀ s : I, (f (ℓ s) : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) :
    linkingHomAlong hK hp f x
        (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) =
      Multiplicative.ofAdd (Knot.lk K γ) := by
  have key := Knot.toAdd_linkingHom_mul hK hp hγ hne (ℓ.map f.continuous) hℓ
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_ofAdd, Knot.lk, Knot.integral_det_eq_linkingIntegral, ← key,
    mul_div_cancel_right₀ _ hpi, round_intCast]
  rfl

/-- Example.  In the complement of the first circle of the Hopf link the loop along the second
circle goes to `-1`. -/
theorem exists_loop_hopf :
    ∃ (x : ↥(Set.range (Knot.hopfCurve 0))ᶜ) (ℓ : Path x x),
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = Knot.hopfCurve 1 (2 * Real.pi * s)) ∧
        linkingHomAlong (K := Knot.hopfCurve 0)
            ((Knot.contDiff_hopfCurve 0).of_le (by exact_mod_cast le_top))
            (Knot.periodic_hopfCurve 0)
            (ContinuousMap.id _) x
            (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) =
          Multiplicative.ofAdd (-1) := by
  have hne : ∀ s t, Knot.hopfCurve 0 s ≠ Knot.hopfCurve 1 t := fun s t h => by
    simpa using (Knot.hopfCurve_injective h).1
  have hc : ContDiff ℝ 1 (Knot.hopfCurve 1) :=
    (Knot.contDiff_hopfCurve 1).of_le (by exact_mod_cast le_top)
  have hmem : ∀ t, Knot.hopfCurve 1 t ∈ (Set.range (Knot.hopfCurve 0))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hne s t hs
  let ℓ : Path (⟨Knot.hopfCurve 1 0, hmem 0⟩ : ↥(Set.range (Knot.hopfCurve 0))ᶜ)
      ⟨Knot.hopfCurve 1 0, hmem 0⟩ :=
    { toFun := fun s => ⟨Knot.hopfCurve 1 (2 * Real.pi * s), hmem _⟩
      continuous_toFun := (hc.continuous.comp (by fun_prop)).subtype_mk _
      source' := by simp
      target' := by
        have h := Knot.periodic_hopfCurve 1 0
        simp only [zero_add] at h
        simp [h] }
  refine ⟨_, ℓ, fun _ => rfl, ?_⟩
  rw [linkingHomAlong_eq_lk _ _ _ ℓ hc hne fun _ => rfl, Knot.lk, Knot.integral_det_hopfCurve]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [neg_div, div_self hpi]
  congr 1
  norm_num

/-- Property.  The homomorphism is natural in the space: along a composite `f ∘ g` it is the
homomorphism along `f` after the map that `g` induces. -/
theorem linkingHomAlong_comp (f : C(X, ↥(Set.range K)ᶜ)) {Y : Type*} [TopologicalSpace Y]
    (g : C(Y, X))
    (y : Y) : linkingHomAlong hK hp (f.comp g) y =
      (linkingHomAlong hK hp f (g y)).comp (Abelianization.map (FundamentalGroup.map g y)) := by
  ext a
  obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  rfl

/-- What does not link.  Along a map from a simply connected space, such as a disc, the homomorphism
is trivial: a closed curve that bounds a disc in the complement of `K` does not link `K`. -/
theorem linkingHomAlong_eq_one [SimplyConnectedSpace X] (f : C(X, ↥(Set.range K)ᶜ)) (x : X) :
    linkingHomAlong hK hp f x = 1 := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  rw [Subsingleton.elim b 1]
  exact map_one _

/-- The linking homomorphism of a link.  For a component of a link in `ℝ³` and the inclusion of the
complement of the link, the homomorphism is the official one of that component. -/
theorem linkingHomAlong_complementInclusion {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (x : L.complement)
    (a : FundamentalGroup L.complement x) :
    linkingHomAlong ((L.contDiff i).of_le (by exact_mod_cast le_top)) (L.periodic i)
      (L.complementInclusion i) x (Abelianization.of a) = componentLinkingHom L i x a := by
  obtain ⟨γ, ℓ, hγ, hγp, hℓ, rfl⟩ := LinkingVector.exists_closedCurve L.complement x a
  have h1 : componentLinkingHom L i x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
      Multiplicative.ofAdd (Knot.lk (L i) γ) :=
    congrArg (fun v : Multiplicative (Fin n → ℤ) => Multiplicative.ofAdd (Multiplicative.toAdd v i))
      ((existsUnique_isLinkingHom L x).choose_spec.1 γ ℓ hγ hγp hℓ)
  have hmem : ∀ t, γ t ∈ L.complement := fun t => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hγp.exists_mem_Ico₀ Real.two_pi_pos t
    have h := (ℓ ⟨s / (2 * Real.pi), div_nonneg hs0 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hs1.le⟩).2
    rw [hℓ] at h
    rw [hs]
    convert h using 2
    field_simp
  rw [h1]
  exact linkingHomAlong_eq_lk _ _ (L.complementInclusion i) ℓ (hγ.of_le (by exact_mod_cast le_top))
    (fun u t => (L.mem_complement (γ t)).1 (hmem t) i u) hℓ

end Published3.LinkingAlongSanity
