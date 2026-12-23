import Canon.Topology.Knot.Khovanov.Frobenius
import Mathlib.RingTheory.Algebraic.MvPolynomial

noncomputable section

open scoped TensorProduct

namespace Khovanov.FrobeniusWideningUngradedCoaction

/-- The ideal `A(c - 1)` of `A = ℤ[c][X]/(X²)`.

Catalogue: qt-con-comultiplication-map-m. -/
def collapseIdeal : Ideal (DualNumber GroundRing) :=
  Ideal.span {algebraMap GroundRing (DualNumber GroundRing) (GroundRing.c - 1)}

/-- The `A`-module `M = A ⧸ A(c - 1)` over `R = ℤ[c]`, on which `c` acts as `1`.

Catalogue: qt-con-comultiplication-map-m. -/
abbrev CollapsedModule : Type := DualNumber GroundRing ⧸ collapseIdeal

/-- `c` acts as the identity on `M = A ⧸ A(c - 1)`.

Catalogue: qt-con-comultiplication-map-m. -/
theorem c_smul_collapsed (m : CollapsedModule) : GroundRing.c • m = m := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [← Ideal.Quotient.mkₐ_eq_mk GroundRing, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq, Algebra.smul_def]
  have h : algebraMap GroundRing (DualNumber GroundRing) GroundRing.c * a - a =
      algebraMap GroundRing (DualNumber GroundRing) (GroundRing.c - 1) * a := by
    rw [map_sub, map_one, sub_mul, one_mul]
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- `A(c - 1)` is a proper ideal: it lies in the kernel of `r + sX ↦ r(1)`.

Catalogue: qt-con-comultiplication-map-m. -/
theorem collapseIdeal_ne_top : collapseIdeal ≠ ⊤ := by
  intro h
  let φ : DualNumber GroundRing →+* ℤ := (MvPolynomial.eval fun _ => (1 : ℤ)).comp
    (TrivSqZeroExt.fstHom GroundRing GroundRing GroundRing).toRingHom
  have hle : collapseIdeal ≤ RingHom.ker φ := by
    rw [collapseIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker]
    simp [φ, GroundRing.c, TrivSqZeroExt.algebraMap_eq_inl]
  rw [h, top_le_iff] at hle
  exact RingHom.ker_ne_top φ hle

/-- `M = A ⧸ A(c - 1)` is not the zero module.

Catalogue: qt-con-comultiplication-map-m. -/
theorem nontrivial_collapsed : Nontrivial CollapsedModule :=
  Ideal.Quotient.nontrivial_iff.2 collapseIdeal_ne_top

/-- Our reading of the source's standing assumption on `M` fails in Lean: `M` carries no `ℤ`-grading `M = ⊕ M_j`
with `R_i M_j ⊆ M_{i+j}` (`R = ℤ[c]`, `deg c = 2`), so it is no graded `A`-module.
See more: Khovanov, A categorification of the Jones polynomial, §8.1, unnumbered, pdf p. 47.
Catalogue: qt-con-comultiplication-map-m. -/
theorem not_exists_grading_collapsed :
    ¬ ∃ g : ℤ → Submodule ℤ CollapsedModule,
      DirectSum.IsInternal g ∧ SetLike.GradedSMul GroundRing.grading g := by
  rintro ⟨g, hint, hsmul⟩
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    MvPolynomial.isWeightedHomogeneous_X (R := ℤ) (fun _ : Unit => (2 : ℤ)) ()
  have hbot : ∀ j, g j = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro m hm
    have h2 : GroundRing.c • m ∈ g (2 + j) := hsmul.smul_mem hc hm
    rw [c_smul_collapsed] at h2
    have hdis := hint.submodule_iSupIndep.pairwiseDisjoint (show j ≠ 2 + j by omega)
    exact Submodule.disjoint_def.1 hdis m hm h2
  have htop : (⊥ : Submodule ℤ CollapsedModule) = ⊤ := by
    rw [← hint.submodule_iSup_eq_top]
    exact (iSup_eq_bot.2 hbot).symm
  have := nontrivial_collapsed
  exact bot_ne_top htop

/-- The printed case: the parameter `c` of `R = ℤ[c]` is the variable, transcendental over `ℤ`.
See more: Khovanov, A categorification of the Jones polynomial, §8.1, unnumbered, pdf p. 47.
Catalogue: qt-con-comultiplication-map-m. -/
theorem transcendental_groundRing_c : Transcendental ℤ GroundRing.c :=
  MvPolynomial.transcendental_X ℤ ()

/-- Our reading of the source's standing assumption on `c` fails in Lean at the instance: `c := 1` is algebraic over
`ℤ`, so it is not the variable of `ℤ[c]`.
See more: Khovanov, A categorification of the Jones polynomial, §8.1, unnumbered, pdf p. 47.
Catalogue: qt-con-comultiplication-map-m. -/
theorem not_transcendental_one : ¬ Transcendental ℤ (1 : GroundRing) := fun h =>
  h isAlgebraic_one

/-- The parameter `1` of the instance is not the variable `c`.
See more: Khovanov, A categorification of the Jones polynomial, §8.1, unnumbered, pdf p. 47.
Catalogue: qt-con-comultiplication-map-m. -/
theorem one_ne_groundRing_c : (1 : GroundRing) ≠ GroundRing.c := fun h =>
  not_transcendental_one (by rw [h]; exact transcendental_groundRing_c)

/-- At `M = A ⧸ A(c - 1)`, parameter `1`: the counit law `(ε ⊗ id) Δ_M(t) = t`.
See more: Khovanov, A categorification of the Jones polynomial, §8.1, unnumbered, pdf p. 47.
Catalogue: qt-con-comultiplication-map-m. -/
theorem counit_deformedCoaction_collapsed (t : CollapsedModule) :
    TensorProduct.lid GroundRing CollapsedModule (LinearMap.rTensor CollapsedModule
      (deformedCounit GroundRing 1) (deformedCoaction CollapsedModule 1 t)) = t := by
  have key : ∀ {M : Type} [AddCommGroup M] [Module GroundRing M]
      [Module (DualNumber GroundRing) M] [IsScalarTower GroundRing (DualNumber GroundRing) M]
      (c : GroundRing) (s : M), TensorProduct.lid GroundRing M (LinearMap.rTensor M
        (deformedCounit GroundRing c) (deformedCoaction M c s)) = s := by
    intro M _ _ _ _ c s
    simp [deformedCoaction, deformedCounit, counit]
  exact key 1 t

/-- At `M = A ⧸ A(c - 1)`, parameter `1`, the map `Δ_M` is not zero: the witness is not
degenerate.
See more: Khovanov, A categorification of the Jones polynomial, §8.1, unnumbered, pdf p. 47.
Catalogue: qt-con-comultiplication-map-m. -/
theorem deformedCoaction_collapsed_ne_zero :
    deformedCoaction (R := GroundRing) CollapsedModule 1 ≠ 0 := fun h => by
  have h1 := counit_deformedCoaction_collapsed 1
  rw [h, LinearMap.zero_apply, map_zero, map_zero] at h1
  exact collapseIdeal_ne_top (Ideal.Quotient.zero_eq_one_iff.1 h1)

end Khovanov.FrobeniusWideningUngradedCoaction
