/-
Tests for the action of the skein algebra of the boundary on the skein module of a handlebody.
-/
import Canon.WRT.HandlebodyAction
import Canon.WRT.BHMVSpace.Sanity
import Canon.Lemmas.WRT.HandlebodyModule
import Canon.Lemmas.WRT.EmptyVector

/-!
# Tests for `WRT.handlebodyAction`

* Existence and uniqueness: a linear map is unital, multiplicative and has the values of the
  rule exactly when it is the action.
* Values: the product of the classes of a framed link of the thickened surface and of a framed
  link of the handlebody off the collar is the class of their union through the collar; every
  framed link of the handlebody is isotopic to one off the collar, so the products of all
  classes are given by this rule; the action is the only bilinear map with these values.
* The source's form: the unit acts as the identity and a product `x * y` acts as `y` followed by
  `x`, so that the action is a homomorphism of algebras to the endomorphisms of the skein module
  of the handlebody, a left module structure; over a nontrivial ring it is not zero.
* The action induces the operators of the Witten–Reshetikhin–Turaev representation on the
  quotient by the kernel of the Hopf pairing.
* Genus one, the solid torus bounded by the Clifford torus, which is the first handlebody of a
  Heegaard splitting: the meridian acts on the class of the empty link by `-(A² + A⁻²)` and on
  the class of the core by `-(A⁴ + A⁻⁴)`; the curves of slope `(1, q)` send the empty link to
  multiples of the core; the meridian and the longitude do not commute on the empty link.
-/

namespace WRT

open scoped Manifold ContDiff
open Skein Set HeegaardSplittingSanity

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **Existence and uniqueness.**  A linear map from the skein algebra of the surface to the
endomorphisms of the skein module of the handlebody is unital, multiplicative and has the values
`[i(L₁) ∪ L₂]` of the rule exactly when it is the action.  From right to left this is existence:
the action has the two laws and these values.  From left to right it is uniqueness. -/
theorem isModuleStructure_iff_eq_handlebodyAction (s : HeegaardSplitting oF g) (R : Type*)
    [CommRing R] (A : Rˣ)
    (act : SkeinAlgebra oF R A →ₗ[R] Module.End R (SkeinModule s.lowerOrientation R A)) :
    ((act 1 = 1 ∧ ∀ x y : SkeinAlgebra oF R A, act (x * y) = act x * act y) ∧
      ∀ (L₁ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ K : FramedLink (𝓡 3) s.lower),
        Disjoint (Set.range s.collar) (L₂ : Set s.lower) →
        (K : Set s.lower) = s.collar '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set s.lower) →
          act (SkeinModule.mk (thickenedOrientation oF) R A L₁)
            (SkeinModule.mk s.lowerOrientation R A L₂) =
              SkeinModule.mk s.lowerOrientation R A K) ↔
      act = handlebodyAction s R A := by
  have hspec := (s.existsUnique_moduleCollarAction R A).exists.choose_spec
  exact ⟨fun hact => (s.existsUnique_moduleCollarAction R A).unique hact hspec,
    fun hact => hact ▸ hspec⟩

/-- **The rule `[L₁] · [L₂] = [i(L₁) ∪ L₂]`.**  The class of a framed link `L₁` of the thickened
surface acts on the class of a framed link `L₂` of the handlebody that does not meet the collar
as the class of every framed link whose points are those of `L₂` and of the copy of `L₁` in the
collar. -/
theorem handlebodyAction_mk_mk (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    {L₁ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L₂ K : FramedLink (𝓡 3) s.lower}
    (hoff : Disjoint (Set.range s.collar) (L₂ : Set s.lower))
    (hK : (K : Set s.lower) = s.collar '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set s.lower)) :
    handlebodyAction s R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
        (SkeinModule.mk s.lowerOrientation R A L₂) = SkeinModule.mk s.lowerOrientation R A K :=
  ((isModuleStructure_iff_eq_handlebodyAction s R A _).2 rfl).2 L₁ L₂ K hoff hK

/-- **Uniqueness.**  A bilinear map with the values `[i(L₁) ∪ L₂]` on the classes of the framed
links `L₁` of the thickened surface and `L₂` of the handlebody off the collar is the action. -/
theorem eq_handlebodyAction (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    (act : SkeinAlgebra oF R A →ₗ[R] Module.End R (SkeinModule s.lowerOrientation R A))
    (hact : ∀ (L₁ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L₂ : Set s.lower) →
        (K : Set s.lower) = s.collar '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set s.lower) →
          act (SkeinModule.mk (thickenedOrientation oF) R A L₁)
            (SkeinModule.mk s.lowerOrientation R A L₂) = SkeinModule.mk s.lowerOrientation R A K) :
    act = handlebodyAction s R A :=
  (s.existsUnique_collarAction R A).unique hact
    (fun _ _ _ hoff hK => handlebodyAction_mk_mk s R A hoff hK)

/-- The action is the action through the collar from which the operators of the
Witten–Reshetikhin–Turaev representation are induced. -/
theorem handlebodyAction_eq_collarAction (s : HeegaardSplitting oF g) (R : Type*) [CommRing R]
    (A : Rˣ) : handlebodyAction s R A = BHMVSpace.collarAction s R A :=
  (eq_handlebodyAction s R A _ (s.isCollarAction_collarAction R A)).symm

/-- **The rule gives every product.**  Every framed link `L₂` of the handlebody is isotopic to a
framed link `L₂'` that does not meet the collar, and then `[L₁] · [L₂]` is the class of a framed
link whose points are those of `L₂'` and of the copy of `L₁` in the collar. -/
theorem exists_handlebodyAction_mk_mk_eq (s : HeegaardSplitting oF g) (R : Type*) [CommRing R]
    (A : Rˣ) (L₁ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ : FramedLink (𝓡 3) s.lower) :
    ∃ L₂' K : FramedLink (𝓡 3) s.lower, L₂.IsotopicB L₂' ∧
      Disjoint (Set.range s.collar) (L₂' : Set s.lower) ∧
      (K : Set s.lower) = s.collar '' (L₁ : Set (F × ℝ)) ∪ (L₂' : Set s.lower) ∧
      handlebodyAction s R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
          (SkeinModule.mk s.lowerOrientation R A L₂) = SkeinModule.mk s.lowerOrientation R A K := by
  have := s.compactSpace
  obtain ⟨L₂', hiso, hoff⟩ :=
    s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L₂
  obtain ⟨K, hK⟩ :=
    s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar L₁ hoff
  refine ⟨L₂', K, hiso, hoff, hK, ?_⟩
  rw [SkeinModule.mk_eq_of_isotopic s.lowerOrientation R A hiso]
  exact handlebodyAction_mk_mk s R A hoff hK

/-- **The unit acts as the identity**: the class of the empty link of the thickened surface
fixes every skein of the handlebody. -/
theorem handlebodyAction_one (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    handlebodyAction s R A 1 = 1 := by
  rw [handlebodyAction_eq_collarAction]
  exact LinearMap.ext fun u => s.collarAction_one R A u

/-- **A left action**: the product `x * y` of two skeins of the surface, `x` stacked above `y`,
acts on the skeins of the handlebody as `y` followed by `x`. -/
theorem handlebodyAction_mul (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    (x y : SkeinAlgebra oF R A) :
    handlebodyAction s R A (x * y) = handlebodyAction s R A x * handlebodyAction s R A y := by
  rw [handlebodyAction_eq_collarAction]
  exact LinearMap.ext fun u => s.collarAction_mul R A x y u

/-- **The source's form: a left module over the skein algebra of the boundary.**  The action
is a homomorphism of algebras from the skein algebra of the surface to the endomorphisms of
the skein module of the handlebody. -/
theorem exists_algHom_handlebodyAction (s : HeegaardSplitting oF g) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (SkeinModule s.lowerOrientation R A),
      ∀ x, ρ x = handlebodyAction s R A x :=
  ⟨AlgHom.ofLinearMap (handlebodyAction s R A) (handlebodyAction_one s R A)
    (handlebodyAction_mul s R A), fun _ => rfl⟩

/-- **The action induces the Witten–Reshetikhin–Turaev operators.**  The class of `x · u` in the
quotient of the skein module of the handlebody by the kernel of the Hopf pairing is the image of
the class of `u` under the operator of `x`. -/
theorem mk_handlebodyAction (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    (x : SkeinAlgebra oF R A) (u : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.mk s R A (handlebodyAction s R A x u) =
      skeinOperator s R A x (BHMVSpace.mk s R A u) := by
  rw [handlebodyAction_eq_collarAction]
  exact (s.skeinOperator_mk R A x u).symm

/-- **The action is not zero** over a nontrivial ring: the unit of the skein algebra does not
kill the class of the empty link of the handlebody. -/
theorem handlebodyAction_one_mk_empty_ne_zero (s : HeegaardSplitting oF g) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) :
    handlebodyAction s R A 1 (SkeinModule.mk s.lowerOrientation R A ∅) ≠ 0 := by
  rw [handlebodyAction_one]
  intro h
  exact s.mk_mk_empty_ne_zero R A (by rw [show SkeinModule.mk s.lowerOrientation R A ∅ = 0 from h,
    map_zero])

end General

section Clifford

variable {R : Type*} [CommRing R]
  {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hoN : (thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar)

/-- **Genus one: the meridian bounds a disc in the solid torus.**  For the Heegaard splitting of
genus one along the Clifford torus, the meridian of the first solid torus, the curve of slope
`(0, 1)` of the torus, acts on the class of the empty link as the scalar `-(A² + A⁻²)`. -/
theorem handlebodyAction_meridian (A : Rˣ) :
    handlebodyAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) := by
  rw [handlebodyAction_eq_collarAction]
  exact BHMVSpaceSanity.collarAction_meridian hoN A

/-- **The genus-one example exists.**  There is a Heegaard splitting of genus one of the
3-sphere whose first handlebody is the open solid torus inside the Clifford torus and whose
two-sided collar is that of the Clifford torus; in it the meridian acts on the class of the
empty link as the scalar `-(A² + A⁻²)`. -/
theorem exists_heegaardSplitting_handlebodyAction_meridian (A : Rˣ) :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar ∧
        handlebodyAction s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
            (SkeinModule.mk s.lowerOrientation R A ∅) =
          -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            SkeinModule.mk s.lowerOrientation R A ∅) := by
  obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
  exact ⟨cliffordSplitting oN hoN, rfl, rfl, handlebodyAction_meridian hoN A⟩

/-- **Genus one: the curves which run once along the core.**  The curve of slope `(1, q)` of
the torus acts on the class of the empty link as `(-A³)^(-q)` times the longitude, the curve of
slope `(1, 0)`: pushed into the solid torus it is the core with `-q` more twists. -/
theorem handlebodyAction_torusCurve_one (A : Rˣ) (q : ℤ) :
    handlebodyAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 q))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
      (((-(A ^ 3)) ^ (-q) : Rˣ) : R) •
        handlebodyAction (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) := by
  rw [handlebodyAction_eq_collarAction]
  exact BHMVSpaceSanity.collarAction_torusCurve_one hoN A q

/-- **Genus one: the meridian on the core.**  On the class of the core of the solid torus, the
class `(1, 0) · [∅]`, the meridian acts as the scalar `-(A⁴ + A⁻⁴)`. -/
theorem handlebodyAction_meridian_longitude (A : Rˣ) :
    handlebodyAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (handlebodyAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) =
      -(((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        handlebodyAction (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) := by
  rw [handlebodyAction_eq_collarAction]
  exact BHMVSpaceSanity.collarAction_meridian_longitude hoN A

/-- **The order of the factors matters**: over a field, when `A² + A⁻² ≠ 0` and
`A⁴ + A⁻⁴ ≠ A² + A⁻²`, the meridian followed by the longitude and the longitude followed by the
meridian send the class of the empty link of the solid torus to different skeins. -/
theorem handlebodyAction_meridian_longitude_ne {k : Type*} [Field k] (A : kˣ)
    (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
      (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) :
    handlebodyAction (cliffordSplitting oN hoN) k A
        (curveClass Surface.torusOrientation k A (torusCurve 0 1))
        (handlebodyAction (cliffordSplitting oN hoN) k A
          (curveClass Surface.torusOrientation k A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation k A ∅)) ≠
      handlebodyAction (cliffordSplitting oN hoN) k A
        (curveClass Surface.torusOrientation k A (torusCurve 1 0))
        (handlebodyAction (cliffordSplitting oN hoN) k A
          (curveClass Surface.torusOrientation k A (torusCurve 0 1))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation k A ∅)) := by
  rw [handlebodyAction_meridian_longitude hoN A, handlebodyAction_meridian hoN A, map_neg,
    map_smul]
  intro h
  have h0 : handlebodyAction (cliffordSplitting oN hoN) k A
      (curveClass Surface.torusOrientation k A (torusCurve 1 0))
      (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation k A ∅) ≠ 0 := by
    intro h1
    refine BHMVSpaceSanity.skeinOperator_longitude_ne_zero hoN A hδ ?_
    rw [← mk_handlebodyAction, h1, map_zero]
  have h2 := sub_eq_zero.2 (neg_injective h)
  rw [← sub_smul] at h2
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hne (sub_eq_zero.1 h3)
  · exact h0 h3

/-- **A left action and not a right one, in the genus-one example.**  Over a field, when
`A² + A⁻² ≠ 0` and `A⁴ + A⁻⁴ ≠ A² + A⁻²`, there is a Heegaard splitting of genus one whose first
handlebody is the open solid torus inside the Clifford torus, with the two-sided collar of the
Clifford torus, in which the meridian applied after the longitude and the longitude applied
after the meridian send the class of the empty link to different skeins. -/
theorem exists_heegaardSplitting_handlebodyAction_meridian_longitude_ne {k : Type*} [Field k]
    (A : kˣ) (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
      (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar ∧
        handlebodyAction s k A (curveClass Surface.torusOrientation k A (torusCurve 0 1))
            (handlebodyAction s k A (curveClass Surface.torusOrientation k A (torusCurve 1 0))
              (SkeinModule.mk s.lowerOrientation k A ∅)) ≠
          handlebodyAction s k A (curveClass Surface.torusOrientation k A (torusCurve 1 0))
            (handlebodyAction s k A (curveClass Surface.torusOrientation k A (torusCurve 0 1))
              (SkeinModule.mk s.lowerOrientation k A ∅)) := by
  obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
  exact ⟨cliffordSplitting oN hoN, rfl, rfl, handlebodyAction_meridian_longitude_ne hoN A hδ hne⟩

end Clifford

end WRT
