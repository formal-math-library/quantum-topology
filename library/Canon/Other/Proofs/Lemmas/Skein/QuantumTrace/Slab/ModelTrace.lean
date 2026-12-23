import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleModel
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceMap
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CornerBand
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeRelations
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.KauffmanRelation
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelStack
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleValues
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# The trace of the model triangle

The model value is multiplicative for the reversed stacking and satisfies the skein relations and
the relations at the edges, so it gives an algebra map. With the corner matrices this is a trace of
the triangle with values that are monomials.

## Main results

* `Canon.QuantumTrace.exists_modelHom`: the algebra map for any weights of the rows.
* `Canon.QuantumTrace.exists_triangleMap`: the trace of the model triangle.
-/

noncomputable section

open Set MulOpposite
open scoped Manifold

namespace Canon.QuantumTrace

open Skein StripModel BasedQuantumTorus

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- The model value of stated tangles over the model triangle is given by an algebra map. -/
theorem exists_modelHom {A : Type*} [Ring A] [Algebra R A] (W : RowWeights ω A) :
    ∃ g : StatedSkeinAlgebra (surface false).puncturedOrientation ω⁻¹ →ₐ[R] Aᵐᵒᵖ,
      ∀ α, unop (g (StatedSkeinAlgebra.mk _ _ α)) = modelValue W α := by
  have hu : ((ω⁻¹) ^ 2 : Rˣ) = smoothingWeight ω true := by simp [smoothingWeight, inv_pow]
  have hu' : ((smoothingWeight ω true)⁻¹ : Rˣ) = smoothingWeight ω false := by
    simp [smoothingWeight]
  obtain ⟨g, hg, -⟩ := StatedSkeinAlgebra.existsUnique_algHom
    (o := (surface false).puncturedOrientation) (u := ω⁻¹) (fun α => op (modelValue W α))
    (fun α β h => by simp only [modelValue_eq_of_isotopyStep h])
    (by simp [modelValue_empty])
    (fun α β => by simp only [modelValue_mul W, op_mul])
    (fun α αA αB hT => by
      simp only [modelValue_kauffman (W := W) (slabValue_kauffman ω) hT, op_add, op_smul, hu, hu'])
    (fun β α hT => by
      simp only [modelValue_trivialLoop (W := W) hT, op_smul, hu, hu']
      congr 1
      simp [smoothingWeight]
      ring)
    (fun β α hT => by
      simp only [modelValue_eq_smul_of_isCapExtension W hT, op_smul, inv_inv]
      simp [capWeight])
    (fun ε β α hT => by simp [modelValue_eq_smul_of_isCapExtension W hT])
    (fun α α' β hT => by
      simp only [modelValue_eq_add_of_isBoundaryTriple W hT, op_add, op_smul, inv_inv])
  exact ⟨g, fun α => by rw [hg α, unop_op]⟩

/-- The model triangle has a trace with the values of the corners, whose values are monomials. -/
theorem exists_triangleMap :
    ∃ g : StatedSkeinAlgebra (discSurface SmoothDisc.trianglePoints).puncturedOrientation
        ω⁻¹ →ₐ[R] (triangleTriangulation.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ,
      triangleTriangulation.HasTriangleValues ω
          (fun α => unop (g (StatedSkeinAlgebra.mk _ _ α))) ∧
        ∀ α, unop (g (StatedSkeinAlgebra.mk _ _ α)) ∈ Submodule.span R
          {monomial ω triangleTriangulation.gluing.skewAdjacency
            (signSum (triangleTriangulation.endEdge α.toTangle) α.state)} := by
  classical
  obtain ⟨hF, hinj⟩ := isIdealTriangle_trianglePoints.numFaces_eq_one_and_side_injective
    triangleTriangulation
  let f₀ : Fin triangleTriangulation.numFaces := (0 : Fin 1)
  have hf : ∀ f', f' = f₀ := fun f' => Fin.ext (by omega)
  let φ := triangleTriangulation.gluing.faceHom ω (f := f₀) hf (hinj f₀)
  obtain ⟨g, hg⟩ := exists_modelHom (cornerWeights ω 0)
  refine ⟨(AlgHom.op φ).comp g,
    ⟨fun α p q hα _ t n hp hq => ?_, fun α p q hα _ i _ _ hh hb => ?_⟩, fun α => ?_⟩
  · obtain rfl := hf t
    show φ (unop (g (StatedSkeinAlgebra.mk _ _ α))) = _
    exact (congrArg φ ((hg α).trans (modelValue_eq_cornerMatrix hα hp hq))).trans
      (triangleTriangulation.gluing.faceHom_cornerMatrix ω hf (hinj f₀) n _ _)
  · exact IdealTriangulation.algHom_returningArc isIdealTriangle_trianglePoints
      triangleTriangulation ((AlgHom.op φ).comp g) hα hh hb
  · show φ (unop (g (StatedSkeinAlgebra.mk _ _ α))) ∈ _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (modelValue_mem_span (ω := ω) α)
    rw [show φ (unop (g (StatedSkeinAlgebra.mk _ _ α))) = _ from congrArg φ ((hg α).trans hc.symm),
      map_smul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
    rw [Set.mem_singleton_iff]
    refine (triangleTriangulation.gluing.faceHom_monomial ω hf (hinj f₀) _).trans
      (congrArg _ (funext fun e => ?_))
    obtain ⟨⟨f', k⟩, rfl⟩ := triangleTriangulation.gluing.exists_side_eq e
    obtain rfl := hf f'
    exact congrFun (triangleTriangulation.gluing.sideExponent_comp_side (hinj f₀) _) k

end Canon.QuantumTrace
