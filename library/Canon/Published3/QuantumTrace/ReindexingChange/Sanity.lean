/-
Tests for the coordinate change of a re-indexing of the edges of an ideal triangulation.
-/
import Canon.Published3.QuantumTrace.ReindexingChange
import Canon.Lemmas.Teichmuller.LambdaTwoFormExamples
import Canon.Lemmas.Topology.Isotopy
import Canon.QuantumTrace.HiattChange

/-!
# Tests for `Published3.reindexingChange`

* Values on the balanced monomials and on the squares of the generators of the edges: the generator
  of the edge `i` of the re-indexed triangulation goes to that of the edge `σ i` of the given one.
* The isomorphism is determined by its values on the balanced monomials.
* Re-indexing by the identity changes nothing, and two successive re-indexings compose.
* It is the coordinate change that Hiatt's family gives to a re-indexing.
* The value on the square of a generator for the once-punctured torus with two edges exchanged.
-/

namespace Published3

namespace ReindexingChangeSanity

open Surface Skein Skein.QuantumTorus

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] {R : Type*} [CommRing R] [IsDomain R]
  (ω : Rˣ) (T : IdealTriangulation S F E)

/-- The element `X_i = Z_i ^ 2` of the square root fraction algebra: the square of the generator of
the edge `i`. -/
noncomputable def edgeSquare [DecidableEq E] (i : E) : ChekhovFock.balancedFraction ω T.side :=
  ⟨toFractionField ω (edgeForm T.side)
      ((ChekhovFock.gen ω T.side i : ChekhovFock R ω T.side) ^ 2),
    (ChekhovFock.toFractionField_mem_balancedFraction_iff ω T.side).2
      (ChekhovFock.gen_sq_mem_balanced ω T.side i)⟩

variable [Finite E]

/-- Value. The balanced monomial with exponents `k` of the re-indexed triangulation goes to the one
with exponents `k ∘ σ⁻¹`: the exponent of the edge `σ i` is that of the edge `i`. -/
theorem reindexingChange_monomial (σ : Equiv.Perm E) (k : E → ℤ)
    (hk : k ∈ balancedExponents (T.relabel σ.symm).side)
    (x : ChekhovFock.balancedFraction ω (T.relabel σ.symm).side)
    (hx : (x : FractionField R ω (edgeForm (T.relabel σ.symm).side)) =
      toFractionField ω _ (ChekhovFock.monomial ω (T.relabel σ.symm).side k)) :
    (reindexingChange ω T σ x : FractionField R ω (edgeForm T.side)) =
      toFractionField ω _ (ChekhovFock.monomial ω T.side (k ∘ σ.symm)) :=
  ChekhovFock.coe_reindexEquiv T.side _ σ.symm _ _ _ ω k hk x hx

/-- Value. The coordinate change sends the element `X_i` of the re-indexed triangulation to the
element `X_{σ i}` of the given one. -/
theorem reindexingChange_edgeSquare [DecidableEq E] (σ : Equiv.Perm E) (i : E) :
    reindexingChange ω T σ (edgeSquare ω (T.relabel σ.symm) i) = edgeSquare ω T (σ i) := by
  have h (T : IdealTriangulation S F E) (i : E) :
      (ChekhovFock.gen ω T.side i : ChekhovFock R ω T.side) ^ 2 =
        ChekhovFock.monomial ω T.side (Pi.single i 2) := by
    rw [← ChekhovFock.coe_gen_zpow]
    rfl
  have h1 := reindexingChange_monomial ω T σ (Pi.single i 2)
    ((ChekhovFock.monomial_mem_balanced_iff ω _).1
      (h (T.relabel σ.symm) i ▸ ChekhovFock.gen_sq_mem_balanced ω (T.relabel σ.symm).side i))
    (edgeSquare ω (T.relabel σ.symm) i)
    (congrArg (toFractionField ω (edgeForm (T.relabel σ.symm).side)) (h (T.relabel σ.symm) i))
  refine Subtype.ext (h1.trans (congrArg (toFractionField ω (edgeForm T.side)) ?_))
  rw [h]
  congr 1
  funext e
  by_cases he : e = σ i
  · subst he
    simp
  · have : σ.symm e ≠ i := fun h' => he (by rw [← h', Equiv.apply_symm_apply])
    simp [he, this]

/-- Property. The values on the balanced monomials determine the coordinate change. -/
theorem eq_reindexingChange (σ : Equiv.Perm E)
    (θ : ChekhovFock.balancedFraction ω (T.relabel σ.symm).side ≃ₐ[R]
      ChekhovFock.balancedFraction ω T.side)
    (h : ∀ k ∈ balancedExponents (T.relabel σ.symm).side,
      ∀ x : ChekhovFock.balancedFraction ω (T.relabel σ.symm).side,
        (x : FractionField R ω (edgeForm (T.relabel σ.symm).side)) =
            toFractionField ω _ (ChekhovFock.monomial ω (T.relabel σ.symm).side k) →
          (θ x : FractionField R ω (edgeForm T.side)) =
            toFractionField ω _ (ChekhovFock.monomial ω T.side (k ∘ σ.symm))) :
    θ = reindexingChange ω T σ := by
  have h1 : θ.toAlgHom = (reindexingChange ω T σ).toAlgHom :=
    ChekhovFock.algHom_ext_balancedFraction ω _ fun k hk x hx =>
      Subtype.ext ((h k hk x hx).trans (reindexingChange_monomial ω T σ k hk x hx).symm)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h1 x

/-- Property. Re-indexing by the identity changes nothing. -/
theorem reindexingChange_one (x : ChekhovFock.balancedFraction ω T.side) :
    reindexingChange ω T 1 x = x := by
  have h1 : (AlgEquiv.refl : ChekhovFock.balancedFraction ω T.side ≃ₐ[R] _) =
      reindexingChange ω T 1 :=
    eq_reindexingChange ω T 1 AlgEquiv.refl fun k _ x hx => hx
  exact (DFunLike.congr_fun h1 x).symm

/-- Property. Re-indexing by `σ` and then by `τ` is re-indexing by `σ * τ`, and the coordinate
changes compose. -/
theorem reindexingChange_mul (σ τ : Equiv.Perm E)
    (x : ChekhovFock.balancedFraction ω (T.relabel (σ * τ).symm).side) :
    reindexingChange ω T (σ * τ) x =
      reindexingChange ω T σ (reindexingChange ω (T.relabel σ.symm) τ x) := by
  have h1 : ((reindexingChange ω (T.relabel σ.symm) τ).trans (reindexingChange ω T σ) :
      ChekhovFock.balancedFraction ω (T.relabel (σ * τ).symm).side ≃ₐ[R] _) =
      reindexingChange ω T (σ * τ) :=
    eq_reindexingChange ω T (σ * τ) _ fun k hk x hx => by
      have h2 := reindexingChange_monomial ω (T.relabel σ.symm) τ k hk x hx
      have h3 := reindexingChange_monomial ω T σ (k ∘ τ.symm) ?_
        (reindexingChange ω (T.relabel σ.symm) τ x) h2
      · exact h3
      · intro f
        have h4 := hk f
        exact h4
  exact (DFunLike.congr_fun h1 x).symm

/-- Link. Hiatt's family of coordinate changes has this one for a re-indexing of the edges. -/
theorem isHiattChange_reindexingChange [DecidableEq F] [DecidableEq E] (σ : Equiv.Perm E) :
    IsHiattChange ω T (T.relabel σ.symm) (reindexingChange ω T σ) :=
  IsHiattChange.reindex T (T.relabel σ.symm) σ.symm (Equiv.refl F) (fun _ => 0) _
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by
      rw [T.relabel_edgeSet σ.symm e]
      simp⟩ (fun f k => by simp) (reindexingChange_monomial ω T σ)

/-- Example. On the once-punctured torus with two triangles and the edges `0, 1, 2`, with the edges
`0` and `1` exchanged, over the integers at `ω = 1`: the square of the generator of the edge `0`
goes to the square of the generator of the edge `1`. -/
theorem reindexingChange_torus
    (x : ChekhovFock.balancedFraction (1 : ℤˣ)
      (Teichmuller.LambdaTwoFormExample.torus.relabel (Equiv.swap 0 1).symm).side)
    (hx : (x : FractionField ℤ 1 (edgeForm
        (Teichmuller.LambdaTwoFormExample.torus.relabel (Equiv.swap 0 1).symm).side)) =
      toFractionField 1 _ (ChekhovFock.monomial 1
        (Teichmuller.LambdaTwoFormExample.torus.relabel (Equiv.swap 0 1).symm).side
          (Pi.single 0 2))) :
    (reindexingChange 1 Teichmuller.LambdaTwoFormExample.torus (Equiv.swap 0 1) x :
        FractionField ℤ 1 (edgeForm Teichmuller.LambdaTwoFormExample.torus.side)) =
      toFractionField 1 _
        (ChekhovFock.monomial 1 Teichmuller.LambdaTwoFormExample.torus.side (Pi.single 1 2)) := by
  have h (T : IdealTriangulation (IdealRealization Teichmuller.LambdaTwoFormExample.torusSide)
      (Fin 2) (Fin 3)) (i : Fin 3) :
      (edgeSquare (1 : ℤˣ) T i : FractionField ℤ 1 (edgeForm T.side)) =
        toFractionField 1 _ (ChekhovFock.monomial 1 T.side (Pi.single i 2)) := by
    rw [← ChekhovFock.coe_gen_zpow]
    rfl
  rw [show x = edgeSquare 1 (Teichmuller.LambdaTwoFormExample.torus.relabel
      (Equiv.swap 0 1).symm) 0 from Subtype.ext (hx.trans (h _ 0).symm),
    reindexingChange_edgeSquare, h, Equiv.swap_apply_left]

end ReindexingChangeSanity

end Published3
