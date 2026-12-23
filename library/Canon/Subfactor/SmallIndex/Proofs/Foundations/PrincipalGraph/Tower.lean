import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.VertexLabel
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraph.GraphUnique
import Canon.Lemmas.Subfactor.FiniteIndexModule

/-!
# The principal graphs read in the Jones tower

The principal graph of `N ⊆ M`, defined by the bimodules in the tensor powers of `M` over `N`, is
the graph of new projections of the relative commutants `(T 0)' ∩ T k` in any Jones tower, and
the dual principal graph is that of `(T 1)' ∩ T (k + 1)`.

## Main results

* `SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower`: the principal graph.
* `SmallIndexSubfactors.isDualPrincipalGraph_iff_isomorphic_tower`: the dual principal graph.
-/

namespace SmallIndexSubfactors

open Subfactor
open LambdaLattice (IsMinimalProjection)

universe u v w

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The first level of a Jones tower is finitely generated and projective over its bottom. -/
theorem finite_and_projective_baseLevel (hJ : IsJonesTower N M T e tr) :
    Module.Finite (baseLevel T) (T 1) ∧ Module.Projective (baseLevel T) (T 1) := by
  obtain ⟨-, -, hNM, hidx, -, -, -, -, -, ι, hι, -⟩ := hJ
  exact finite_and_projective_of_algEquiv (M := ↥M.toSubalgebra)
    (N := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (N' := baseLevel T)
    ι.toAlgEquiv (fun x => (hι x).symm)
    (VonNeumannAlgebra.finite_and_projective_comap_of_jonesIndex_ne_top hNM hidx)

/-- **The principal graph is the graph of new projections of the tower.** -/
theorem isPrincipalGraph_iff_isomorphic_tower (hJ : IsJonesTower N M T e tr) {V : Type v}
    (Γ : PointedGraph V) :
    N.IsPrincipalGraph M Γ ↔ Γ.Isomorphic (principalGraphOfTower hJ) := by
  have hP : ∀ x : T 1, x ∈ baseLevel T ↔ (x : B) ∈ T 0 := fun _ => Iff.rfl
  have h0 := isMinimalProjection_one_of_isJonesTower hJ
  have hlab := isLabelling_vertexLabel (c := 0) (e' := e) hJ.isAlgebraic.e_zero (fun _ => rfl) hJ
    zero_le_one hP h0
  let x : {p : B // IsMinimalProjection (relativeCommutant (T 0) (T (0 + 0))) p ∧
    p ∉ projectionIdeal (fun k => relativeCommutant (T 0) (T (k + 0))) e 0} := ⟨1, h0⟩
  have hbase := Label.iso_trans
    (depthLabel_iso_of_projectionEquiv hJ zero_le_one hP (Quot.out (Quot.mk _ x)).2.1 h0.1
      (projectionEquiv_quot_out (fun k => relativeCommutant (T 0) (T (k + 0))) e 0 x))
    (depthLabel_one_iso_unit hJ)
  rw [isPrincipalGraph_iff_baseLevel hJ]
  exact isPrincipalGraph_iff_isomorphic ⟨finite_and_projective_baseLevel hJ, _, hlab, hbase⟩

/-- **The dual principal graph is the graph of new projections one step up.** -/
theorem isDualPrincipalGraph_iff_isomorphic_tower (hJ : IsJonesTower N M T e tr) {V : Type v}
    (Γ : PointedGraph V) :
    N.IsDualPrincipalGraph M Γ ↔ Γ.Isomorphic
      (projectionGraph (fun k => relativeCommutant (T 1) (T (k + 1)))
        (fun k => if k = 0 then 0 else e (k + 1)) (isMinimalProjection_one_dual hJ)) := by
  have hP : ∀ x : T 1, x ∈ (⊤ : Subalgebra ℂ (T 1)) ↔ (x : B) ∈ T 1 := mem_top_iff_mem_one
  have h0 := isMinimalProjection_one_dual hJ
  have hlab := isLabelling_vertexLabel (c := 1) (e' := fun k => if k = 0 then 0 else e (k + 1))
    rfl (fun k => if_neg k.succ_ne_zero) hJ le_rfl hP h0
  let x : {p : B // IsMinimalProjection (relativeCommutant (T 1) (T (0 + 1))) p ∧
    p ∉ projectionIdeal (fun k => relativeCommutant (T 1) (T (k + 1)))
      (fun k => if k = 0 then 0 else e (k + 1)) 0} := ⟨1, h0⟩
  have hbase := Label.iso_trans
    (depthLabel_iso_of_projectionEquiv hJ le_rfl hP (Quot.out (Quot.mk _ x)).2.1 h0.1
      (projectionEquiv_quot_out (fun k => relativeCommutant (T 1) (T (k + 1)))
        (fun k => if k = 0 then 0 else e (k + 1)) 0 x))
    (depthLabel_one_iso_unit_top hJ)
  rw [isDualPrincipalGraph_iff_baseLevel hJ]
  exact isDualPrincipalGraph_iff_isomorphic ⟨finite_and_projective_baseLevel hJ, _, hlab, hbase⟩

end SmallIndexSubfactors
