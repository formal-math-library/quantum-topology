/-
Tests for the signature of an oriented manifold that need not be compact.
-/
import Canon.Lemmas.Manifold.SignaturePoint
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Published2.CohomologyWithSupports.IntersectionForm.Sanity
import Canon.Published2.CohomologyWithSupports.Signature

/-!
# Tests for the signature of an oriented manifold

* On a closed manifold it is the signature of the manifold; it is `1` for the complex projective
  plane.
* The opposite orientation has the opposite signature.
* It is `0` for contractible manifolds of positive dimension and in dimensions that are not
  divisible by four.
* It is the number of points of a finite discrete space with positive sign at each point.
-/

namespace Published2.CohomologyWithSupports.SignatureSanity

universe u w

open AlgebraicTopology IntersectionFormSanity Published3 Published3.CompactSupport Set

section General

variable {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {k : ℕ} {M : Type u}
  [TopologicalSpace M] {hM : Topology.IsNManifold (k + k) M}
  {μ ν : TopManifold.ROrientation ℤ (k + k) M}

/-- Property. The opposite orientation has the opposite signature. -/
theorem signature_neg (h : ∀ p, (ν.toFun p).val = -(μ.toFun p).val) :
    signature R hM ν = -signature R hM μ := by
  have hQ : (intersectionForm (R := R) hM ν).toQuadraticMap =
      -(intersectionForm (R := R) hM μ).toQuadraticMap :=
    QuadraticMap.ext fun x => intersectionForm_neg (hM := hM) h x x
  rw [signature, signature, hQ, sigPos_neg, sigNeg_neg, neg_sub]

/-- If all squares of classes are `0`, the signature is `0`. -/
private theorem signature_eq_zero (h : ∀ x, intersectionForm (R := R) hM μ x x = 0) :
    signature R hM μ = 0 := by
  have hQ : -(intersectionForm (R := R) hM μ).toQuadraticMap =
      (intersectionForm (R := R) hM μ).toQuadraticMap :=
    QuadraticMap.ext fun x => (congrArg Neg.neg (h x)).trans (neg_zero.trans (h x).symm)
  rw [signature, sub_eq_zero, ← sigPos_neg, hQ]

/-- Property. The signature is `0` unless the dimension of the manifold is divisible by four. -/
theorem signature_eq_zero_of_odd (hk : Odd k) : signature R hM μ = 0 :=
  signature_eq_zero fun x => self_eq_neg.1 (intersectionForm_eq_neg hk x x)

/-- Value. A contractible manifold of positive dimension, such as `ℝ⁴`, has signature `0`. -/
theorem signature_eq_zero_of_contractibleSpace [ContractibleSpace M] (hk : k ≠ 0) :
    signature R hM μ = 0 := by
  have := subsingleton_singularCohomology_of_contractibleSpace R M R hk
  refine signature_eq_zero fun x => ?_
  rw [Subsingleton.elim x 0, map_zero]

end General

section Closed

variable {k : ℕ} {M : Type} [TopologicalSpace M]

/-- Link. On a closed manifold it is the signature of the manifold. -/
theorem signature_eq_manifoldSignature (hc : TopManifold.IsClosedManifold (2 * k + 2 * k) M)
    {z : singularChain M (2 * k + 2 * k)} (hz : TopManifold.IsFundamentalCycle z)
    {hM : Topology.IsNManifold (2 * k + 2 * k) M}
    {μ : TopManifold.ROrientation ℤ (2 * k + 2 * k) M} (hμ : IsFundamentalChain μ univ z) :
    signature ℝ hM μ = manifoldSignature hc z hz := by
  have := hc.1
  let e : singularCohomologyB ℝ M ℝ (2 * k) ≃ₗ[ℝ]
      LinearMap.range (CompactSupport.toCohomology (X := M) ℝ ℝ (2 * k)) :=
    (LinearEquiv.ofTop _ range_eq_top).symm
  have h := ManifoldSignatureTest.manifoldSignature_eq_sigPos_sub_sigNeg hc hz
    ((intersectionForm hM μ).compl₁₂ e.toLinearMap e.toLinearMap)
    fun φ ψ => intersectionForm_eq_of_compactSpace (hM := hM) hμ rfl rfl
  have hQ : (LinearMap.BilinMap.toQuadraticMap
      ((intersectionForm hM μ).compl₁₂ e.toLinearMap e.toLinearMap)).Equivalent
        (intersectionForm hM μ).toQuadraticMap :=
    ⟨{ e with map_app' := fun x => rfl }⟩
  rw [h, hQ.sigPos_eq, hQ.sigNeg_eq, signature]

/-- Example. The complex projective plane, suitably oriented, has signature `1`. -/
theorem exists_signature_projectivePlane :
    ∃ (hM : Topology.IsNManifold (2 + 2) Kirby.ProjectivePlane)
      (μ : TopManifold.ROrientation ℤ (2 + 2) Kirby.ProjectivePlane), signature ℝ hM μ = 1 := by
  obtain ⟨hM, z, hz, h⟩ := ManifoldSignatureTest.exists_manifoldSignature_projectivePlane
  obtain ⟨μ, hμ⟩ := isFundamentalCycle_iff.1 hz
  exact ⟨isNManifold_carrier ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩, μ,
    (signature_eq_manifoldSignature hM hz hμ).trans h⟩

end Closed

/-- Example. A discrete space with positive sign at each point has the number of its points as
signature.  For infinitely many points the form is defined on a space of infinite dimension, and the
signature is `0`. -/
theorem signature_of_discreteTopology {M : Type u} [TopologicalSpace M] [DiscreteTopology M]
    {hM : Topology.IsNManifold (0 + 0) M} {μ : TopManifold.ROrientation ℤ (0 + 0) M}
    (hμ : ∀ p, IsFundamentalChain μ {p} (Finsupp.single (SingularSimplex.const p 0) 1)) :
    signature ℝ hM μ = Nat.card M := by
  let f : (M →₀ ℝ) →ₗ[ℝ] LinearMap.range (CompactSupport.toCohomology (X := M) ℝ ℝ 0) :=
    { toFun := fun g => ⟨functionClass ℝ g, (functionClass_mem_range_iff _).2 g.hasFiniteSupport⟩
      map_add' := fun g g' => rfl
      map_smul' := fun r g => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro g g' h
      have h₀ : functionCochain ℝ g - functionCochain ℝ g' = 0 :=
        (Submodule.Quotient.eq _).1 (congrArg Subtype.val h)
      ext p
      rw [← functionCochain_const g p, ← functionCochain_const g' p, sub_eq_zero.1 h₀]
    · intro x
      obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ x.1
      have h : functionClass ℝ (fun p => φ.1 (SingularSimplex.const p 0)) = x.1 := by
        refine Eq.trans (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))) hφ
        obtain ⟨p, rfl⟩ := SingularSimplex.exists_eq_const σ
        exact functionCochain_const (fun p => φ.1 (SingularSimplex.const p 0)) p
      exact ⟨Finsupp.ofSupportFinite _ ((functionClass_mem_range_iff _).1 (h ▸ x.2)), Subtype.ext h⟩
  let e := LinearEquiv.ofBijective f hf
  have hpos : (intersectionForm (R := ℝ) hM μ).toQuadraticMap.PosDef := by
    intro x hx
    obtain ⟨g, rfl⟩ := e.surjective x
    have h : intersectionForm hM μ (e g) (e g) = ∑ᶠ p, g p * g p :=
      intersectionForm_functionClass hμ rfl rfl
    obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 fun h0 : g = 0 => hx (by rw [h0, map_zero])
    refine lt_of_lt_of_eq ?_ h.symm
    exact finsum_pos (fun p => mul_self_nonneg (g p)) ⟨p, mul_self_pos.2 hp⟩
      (g.hasFiniteSupport.subset fun p hp => left_ne_zero_of_mul hp)
  have hdim : Module.finrank ℝ (LinearMap.range (CompactSupport.toCohomology (X := M) ℝ ℝ 0)) =
      Nat.card M := by
    rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne]
  rw [← hdim]
  by_cases hV : Module.Finite ℝ (LinearMap.range (CompactSupport.toCohomology (X := M) ℝ ℝ 0))
  · exact QuadraticForm.sigPos_sub_sigNeg_of_posDef hpos
  · have h0 := Module.finrank_of_not_finite hV
    have h1 := sigPos_le_finrank (intersectionForm (R := ℝ) hM μ).toQuadraticMap
    have h2 := sigPos_le_finrank (-(intersectionForm (R := ℝ) hM μ).toQuadraticMap)
    rw [sigPos_neg] at h2
    rw [signature]
    omega

end Published2.CohomologyWithSupports.SignatureSanity
