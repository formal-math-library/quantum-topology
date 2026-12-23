import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.Exponent
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Parameters
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Copies
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Relation
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Partners in cubic relations

A loop that meets another once in a punctured torus is in the cubic relation with it of parameter
`A²`; for two axes of a four-holed sphere the commutator is in the exact relation of parameter
`A⁴`, also where the other axis is in it only up to a term that commutes with the loop.

## Main results

* `Canon.SkeinAlgebra.skein_ne_zero`, `Canon.SkeinAlgebra.commutator_ne_zero`
* `Canon.SkeinAlgebra.cubic_of_puncturedTorus`, `Canon.SkeinAlgebra.cubic_of_pillowMap`
* `Canon.orderOf_pow_two_eq_of_not_four_dvd`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

/-- If the order of `ζ` is not divisible by four, `ζ²` has the order of `ζ⁴`. -/
theorem orderOf_pow_two_eq_of_not_four_dvd {G : Type*} [Monoid G] {ζ : G} (hζ : IsOfFinOrder ζ)
    (h4 : ¬4 ∣ orderOf ζ) : orderOf (ζ ^ 2) = orderOf (ζ ^ 4) := by
  obtain ⟨hN, ⟨ho, h⟩ | ⟨-, h⟩⟩ := orderOf_eq_or_eq_two_mul hζ h4
  · rw [(Nat.coprime_two_right.2 ho).orderOf_pow, h]
  · rw [orderOf_pow_of_dvd two_ne_zero (h ▸ dvd_mul_right _ _), h]
    omega

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- The class of a loop bounding no disc is the exponent of a diagram. -/
lemma single_mem_range_exponent {γ : SimpleClosedCurve I F} (hγ : ¬γ.BoundsDisc) :
    Finsupp.single (Quot.mk _ γ) 1 ∈
      Set.range (SimpleDiagram.exponent (I := I) (F := F)) := by
  obtain ⟨D, hD⟩ := (SimpleDiagram.empty I F).exists_exponent_eq_add (fun _ : Fin 1 => γ)
    Subsingleton.pairwise (fun _ => by simp [SimpleDiagram.support, SimpleDiagram.empty])
    fun _ => hγ
  exact ⟨D, hD.trans (by simp [SimpleDiagram.exponent, SimpleDiagram.empty])⟩

/-- A loop bounding no disc has non-zero skein when flat lifts of multicurves are independent. -/
theorem skein_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hind : LinearIndependent R fun q : Multicurve I F => mk o R A (Quot.out q).flatLift)
    {γ : SimpleClosedCurve I F} (hγ : ¬γ.BoundsDisc) : γ.skein o R A ≠ 0 := by
  have := (linearIndepOn_monomial o R A hind).ne_zero (single_mem_range_exponent hγ)
  rwa [monomial_single] at this

/-- Loops bounding no disc that are not isotopic have different skeins when flat lifts of
multicurves are independent. -/
theorem skein_ne_skein {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hind : LinearIndependent R fun q : Multicurve I F => mk o R A (Quot.out q).flatLift)
    {γ δ : SimpleClosedCurve I F} (hγ : ¬γ.BoundsDisc) (hδ : ¬δ.BoundsDisc)
    (h : ¬γ.IsIsotopic δ) : γ.skein o R A ≠ δ.skein o R A := fun he => by
  have := (linearIndepOn_monomial o R A hind).injOn (single_mem_range_exponent hγ)
    (single_mem_range_exponent hδ)
    (show monomial o R A _ = monomial o R A _ by rw [monomial_single, monomial_single]; exact he)
  exact h (SimpleClosedCurve.isIsotopic_equivalence.eqvGen_iff.1
    (Quot.eqvGen_exact (Finsupp.single_left_injective one_ne_zero this)))

/-- A commutator that is a non-zero multiple of the difference of two loops bounding no disc and
not isotopic is not zero. -/
theorem commutator_ne_zero {k : Type*} [Field k] {A : kˣ}
    (hind : LinearIndependent k fun q : Multicurve I F => mk o k A (Quot.out q).flatLift)
    {γ δ : SimpleClosedCurve I F} (hγ : ¬γ.BoundsDisc) (hδ : ¬δ.BoundsDisc)
    (h : ¬γ.IsIsotopic δ) {x y : SkeinAlgebra o k A} {t : k} (ht : t ≠ 0)
    (he : x * y - y * x = t • (γ.skein o k A - δ.skein o k A)) : x * y - y * x ≠ 0 := by
  rw [he, smul_ne_zero_iff]
  exact ⟨ht, sub_ne_zero.2 (skein_ne_skein hind hγ hδ h)⟩

variable {k : Type*} [Field k] {A : kˣ}

/-- **Once.** The cubic relation in a punctured torus. -/
theorem cubic_of_puncturedTorus {j : Skein.Torus.punctured → F}
    (hj : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ j) (hinj : Function.Injective j)
    (ho : IsOrientationPreserving Skein.Torus.puncturedOrientation o j)
    {c d : SimpleClosedCurve I F} (hc : j '' Skein.Torus.x₁.range = c.range)
    (hd : j '' Skein.Torus.x₂.range = d.range) :
    let C := c.skein o k A
    let D := d.skein o k A
    C * C * D - ((A : k) ^ 2 + ((A : k) ^ 2)⁻¹) • (C * D * C) + D * C * C =
      (-((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) ^ 2) • D := by
  intro C D
  have h := QuantumCommutation.sq_mul_add_mul_sq_of_puncturedTorus k A hj hinj ho c d hc hd
  simp only [sq, mul_inv, Units.val_inv_eq_inv_val, ← mul_assoc] at h ⊢
  exact h

/-- **Twice.** The commutator of two axes of a four-holed sphere is in the exact relation. -/
theorem cubic_of_pillowMap (hE : finrank ℝ E = 2) {P : ℝ × ℝ → F}
    (hP : QuantumCommutation.IsPillowMap o P) {c d : SimpleClosedCurve I F}
    (hc : hP.axisCurve.range = c.range) (hd : hP.crossCurve.range = d.range) :
    let C := c.skein o k A
    let e := c.skein o k A * d.skein o k A - d.skein o k A * c.skein o k A
    C * C * e - ((A : k) ^ 4 + ((A : k) ^ 4)⁻¹) • (C * e * C) + e * C * C =
      (-((A : k) ^ 4 - ((A : k) ^ 4)⁻¹) ^ 2) • e := by
  intro C e
  refine cubic_commutator_of_commute ?_
  have h := hP.commute_sq_mul_add_mul_sq hE k A c d hc hd
  have e₁ : (A : k) ^ 4 = A * A * (A * A) := by ring
  rw [sub_eq_add_neg _ (_ • d.skein o k A), ← neg_smul, neg_neg, e₁, mul_inv, mul_inv]
  simp only [sq, Units.val_inv_eq_inv_val, ← mul_assoc] at h ⊢
  exact h

end SkeinAlgebra

end Canon

end
