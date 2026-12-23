/-
Proof of the semisimplicity of the quotient of the tilting modules by the negligible morphisms.
-/
import Canon.Tilting.Category.Statements
import Canon.Lemmas.RootSystem.AlcoveFinite
import Canon.Lemmas.RootSystem.AlcoveOrigin
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.Tilting.Fusion.Assembly
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.Tilting.Ribbon.Monoidal
import Canon.Lemmas.Tilting.Spine.Criterion

/-!
# The semisimple quotient of the tilting modules: proof

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `d`, and `ζ` a complex
root of unity with `ζ ^ 2` of order `ℓ`, where `ℓ` is at least the Coxeter number if `d` does
not divide `ℓ` and `ℓ / d` is at least the dual Coxeter number if it does.  Under these
conditions the Weyl alcove at `ℓ` contains the weight `0`, and an indecomposable tilting module
of dominant highest weight `x` has nonzero dimension exactly when `x` lies in the alcove.  The
alcove is finite, so up to isomorphism finitely many indecomposable tilting modules have
nonzero dimension, and the quotient of the tilting modules by the negligible morphisms is a
fusion category whose simple objects are their classes.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **Semisimplicity of the quotient of the tilting modules by the negligible morphisms.**  For
the Cartan datum `C` of a simple Lie algebra with lacing number `d` and a complex root of unity
`ζ` with `ζ ^ 2` of order `ℓ`, where `ℓ` is at least the Coxeter number if `d` does not divide
`ℓ` and `ℓ / d` is at least the dual Coxeter number if it does: the tilting modules form a
spherical category, its quotient by the negligible morphisms is a spherical fusion category,
and the simple objects of the quotient are, up to isomorphism and without repetition, the
classes of the indecomposable tilting modules with highest weight in the Weyl alcove at `ℓ`.

Route: Sawin, Theorem 5, and Barrett and Westbury, Theorem 6.11, draw the statement from
Andersen's criterion (Sawin, Theorem 2 with Lemma 9): an indecomposable tilting module has
nonzero dimension exactly when its highest weight lies in the alcove.  The criterion is
`dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove`; it asks that `0` lie in the alcove, which is
`CartanDatum.IsSimple.zero_mem_alcove` under the two conditions on `ℓ`.  It rests on the linkage
principle (`hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting`) and, in the alcove,
on the simplicity of the Weyl module (`eq_bot_or_eq_top_of_mem_alcove`) and Weyl's formula for its
dimension (`trace_K_neg_twoRho_mul_qWeylProduct_of_mem_alcove`).  The closure of the tilting
modules under duals is `isTilting_rightDual`, under tensor products
`isMonoidal_isTilting_of_isFiniteType`, from the canonical bases of tensor products
(`exists_hasFiltration_tensorMinus`).  The indecomposable tilting module of every dominant
highest weight exists (`exists_isIndecomposableTilting_of_isDominant_of_isFiniteType`), it is
determined by the weight up to isomorphism (Sawin, Proposition 4:
`nonempty_iso_of_isIndecomposableTilting_of_isFiniteType`), and every tilting module without
idempotents is one of them (Sawin, Corollary 5:
`exists_isIndecomposableTilting_of_isFiniteType`).  The passage to the quotient
(Sawin, proof of Theorem 5) is `isFusion_quotient_negligible_of_forall_dim_ne_zero_iff`,
applied to the alcove, which is finite (`CartanDatum.finite_alcove`) and consists of dominant
weights (`CartanDatum.isDominant_of_mem_alcove`).  Departures: the source says only that the
quotient is therefore semisimple with the named simple objects; here this is the recognition
theorem `isFusion_quotient_negligible_of_finite`, from the decomposition of tilting modules
into indecomposable ones and the nilpotence of the non-invertible endomorphisms of an
indecomposable module.  Within the criterion, Lemma 11 of Sawin is used in a form which differs from the one we read there:
its translation weight `γ` is any dominant weight, not a weight of the alcove, and the order
claim of its proof, as we read it, is replaced by strong linkage, carried along the walk over the alcoves; and
the datum `E₈` at `ℓ = 30`, where no weight lies on the upper wall of the alcove alone, is
treated apart, through the tilting module of the highest root. -/
theorem isFusion_quotient_negligible_proved (hC : C.IsSimple) (ζ : ℂˣ) (_hζ : IsOfFinOrder ζ)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      IsSpherical (isTilting C ζ).FullSubcategory ∧
      IsSpherical (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      TensorCat.IsFusion ℂ
        (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      (∀ x ∈ C.alcove (orderOf (ζ ^ 2)),
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          Simple ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      (∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ y ∈ C.alcove (orderOf (ζ ^ 2)),
        ∀ T T' : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
        Nonempty ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
        x = y) ∧
      ∀ X : (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient, Simple X →
        ∃ x ∈ C.alcove (orderOf (ζ ^ 2)), ∃ T : (isTilting C ζ).FullSubcategory,
          IsIndecomposableTilting C ζ x T.obj ∧ Nonempty (X ≅ (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) := by
  have hF : Fact C.IsFiniteType := ⟨hC.1⟩
  have hD : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have hM : (isTilting C ζ).IsMonoidal := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  have h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)) := hC.zero_mem_alcove h1 h2
  refine ⟨hD, hM, isFusion_quotient_negligible_of_forall_dim_ne_zero_iff C ζ (C.finite_alcove _)
    (fun x hx => C.isDominant_of_mem_alcove hx) fun x hx => ⟨?_, fun T hT =>
      (dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0 hx T hT).1⟩⟩
  obtain ⟨T, hT⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC.1 hx
  exact ⟨⟨T, hT.1⟩, hT⟩

end Tilting
