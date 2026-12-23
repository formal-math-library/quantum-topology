import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic.Corner
import Canon.RepresentationTheory.Categorification.KLR.GradedInd.Grading

noncomputable section

open QuiverHecke TensorProduct

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

/-- `ι(x ⊗ 1)` has the degree of `x`: `x ∈ H_d` gives `ι(x ⊗ 1) ∈ H_d` (hull parts,
`klrGradedPart`).

See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem toHom_tmul_one_mem_klrGradedPart {d : ℤ} {x : G.KlrHull k ν.degree}
    (hx : x ∈ G.klrGradedPart k ν.degree d) :
    ι.toHom (x ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) ∈ G.klrGradedPart k μ.degree d := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    subst hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [← Algebra.TensorProduct.one_def]
      exact ι.toHom_one_mem
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have e :
          (Hull.gen _ _ ∅ g * (l.map (Hull.gen _ ν.degree ∅)).prod : G.KlrHull k ν.degree) ⊗ₜ[k]
            (1 : G.KlrHull k ν'.degree) =
          ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) *
            ((l.map (Hull.gen _ ν.degree ∅)).prod ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [e, map_mul]
      exact mul_mem_klrGradedPart (ι.toHom_gen_tmul_one_mem g) ih
  | zero => rw [zero_tmul, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_tmul, map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [← smul_tmul', ι.map_smul]; exact Submodule.smul_mem _ c ha

/-- `ι(1 ⊗ y)` has the degree of `y`: `y ∈ H_e` gives `ι(1 ⊗ y) ∈ H_e` (hull parts,
`klrGradedPart`).

See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem toHom_one_tmul_mem_klrGradedPart {e : ℤ} {y : G.KlrHull k ν'.degree}
    (hy : y ∈ G.klrGradedPart k ν'.degree e) :
    ι.toHom ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] y) ∈ G.klrGradedPart k μ.degree e := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    subst hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [← Algebra.TensorProduct.one_def]
      exact ι.toHom_one_mem
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have e : (1 : G.KlrHull k ν.degree) ⊗ₜ[k]
          (Hull.gen _ _ ∅ g * (l.map (Hull.gen _ ν'.degree ∅)).prod : G.KlrHull k ν'.degree) =
          ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] (Hull.gen _ _ ∅ g : G.KlrHull k ν'.degree)) *
            ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] (l.map (Hull.gen _ ν'.degree ∅)).prod) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [e, map_mul]
      exact mul_mem_klrGradedPart (ι.toHom_one_tmul_gen_mem g) ih
  | zero => rw [tmul_zero, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [tmul_add, map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [tmul_smul, ι.map_smul]; exact Submodule.smul_mem _ c ha

/-- Every parabolic inclusion is graded of degree `0` on the hulls: `x ∈ H_d` and
`y ∈ H_e` give `ι(x ⊗ y) ∈ H_{d+e}` (hull parts, `klrGradedPart`). It holds for every term of the
structure.

See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem toHom_tmul_mem_klrGradedPart {d e : ℤ} {x : G.KlrHull k ν.degree}
    {y : G.KlrHull k ν'.degree} (hx : x ∈ G.klrGradedPart k ν.degree d)
    (hy : y ∈ G.klrGradedPart k ν'.degree e) :
    ι.toHom (x ⊗ₜ[k] y) ∈ G.klrGradedPart k μ.degree (d + e) := by
  have e' : x ⊗ₜ[k] y =
      (x ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) * ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [e', map_mul]
  exact mul_mem_klrGradedPart (ι.toHom_tmul_one_mem_klrGradedPart hx)
    (ι.toHom_one_tmul_mem_klrGradedPart hy)

end KlrParabolicInclusion

end SimpleGraph
