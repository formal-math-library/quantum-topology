import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Seed
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors

/-!
# From the balanced algebra to the torus of the orientation matrix

The shifted edge vectors identify the torus of the orientation matrix at `v` with the opposite of
the balanced Chekhov–Fock algebra at `v⁻¹`. So an embedding of the Muller algebra with balanced
values, unit multiples of the shifted edge monomials on the edges, becomes one which sends the
edges to the generators.

## Main results

* `Canon.TriangleGluing.exists_edgeTorusHom`;
* `Canon.IdealTriangulation.exists_torusEmbedding`.
-/

noncomputable section

open Matrix MulOpposite

namespace Canon

namespace TriangleGluing

open BasedQuantumTorus

variable {E F : Type*} [Fintype E] [Fintype F] {R : Type*} [CommRing R] (G : TriangleGluing E F)

/-- The shifted edge vectors embed the torus of the orientation matrix in the opposite of the
Chekhov–Fock algebra, with the balanced algebra in the image. -/
theorem exists_edgeTorusHom (hc : ∀ c, ¬Relation.TransGen G.NextCorner c c) (v : Rˣ) :
    ∃ ψ : BasedQuantumTorus v G.orientationMatrix →ₐ[R] (G.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ,
      Function.Injective ψ ∧
      (∀ a, ψ (monomial v _ a) = op (monomial v⁻¹ _ (∑ i, a i • G.edgeVector i))) ∧
      ∀ x ∈ G.balancedAlgebra v⁻¹, op x ∈ ψ.range := by
  classical
  let f : (E → ℤ) → (G.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ := fun a =>
    op (monomial v⁻¹ G.skewAdjacency (∑ i, a i • G.edgeVector i))
  have hswap : ∀ a b : E → ℤ,
      b ⬝ᵥ G.orientationMatrix *ᵥ a = -(a ⬝ᵥ G.orientationMatrix *ᵥ b) := fun a b => by
    have hT : G.orientationMatrixᵀ = -G.orientationMatrix :=
      Matrix.ext fun x y => G.orientationMatrix_skew y x
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]
  let ψ := lift (u := v) (L := G.orientationMatrix) f
    (by simp [f, monomial_zero]) fun a b => by
      simp only [f, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [← op_mul, monomial_mul_monomial, G.sum_smul_edgeVector_dotProduct_skewAdjacency hc,
        hswap a b, inv_zpow', neg_neg, add_comm, op_smul]
  have hψ : ∀ a, ψ (monomial v _ a) = f a := lift_monomial _ _ _
  refine ⟨ψ, ?_, hψ, ?_⟩
  · have hinj : Function.Injective fun a : E → ℤ => ∑ i, a i • G.edgeVector i :=
      fun a b e => funext
        (Fintype.linearIndependent_iffₛ.1 (G.edgeVector_linearIndependent hc) a b e)
    have hind : LinearIndependent R (ψ.toLinearMap ∘ basis v G.orientationMatrix) := by
      rw [show ψ.toLinearMap ∘ basis v G.orientationMatrix = f from
        funext fun a => (congrArg ψ (basis_apply v _ a)).trans (hψ a)]
      exact ((linearIndependent_monomial v⁻¹ G.skewAdjacency).comp _ hinj).map'
        (opLinearEquiv R).toLinearMap (LinearEquiv.ker _)
    have := Submodule.range_ker_disjoint hind
    rw [(basis v G.orientationMatrix).span_eq, disjoint_iff, top_inf_eq] at this
    exact LinearMap.ker_eq_bot.1 this
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨monomial v _ (G.edgeCoordinate b), (hψ _).trans ?_⟩
      simp only [f, G.sum_edgeCoordinate_smul_edgeVector hc hb]
    | zero => simp
    | add x y _ _ hx hy => rw [op_add]; exact add_mem hx hy
    | smul c x _ hx => rw [op_smul]; exact Subalgebra.smul_mem _ hx c

end TriangleGluing

namespace IdealTriangulation

open MarkedSurface BasedQuantumTorus

variable {S : MarkedSurface} (T : IdealTriangulation S) {k : Type*} [CommRing k] {v : kˣ}

/-- An embedding of the Muller algebra in the opposite balanced algebra with unit multiples of
shifted edge monomials on the edges gives one in the torus of the orientation matrix with the
generators on the edges; unit multiples of shifted edge monomials go to unit multiples of
generators. -/
theorem exists_torusEmbedding (hb : S.BoundaryMarked)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (hμ : Function.Injective μ)
    (hbal : ∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹)
    (hval : ∀ i, ∃ c : kˣ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
      op ((c : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) :
    ∃ φ : MullerAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix,
      Function.Injective φ ∧
      (∀ i L, T.IsEdgeLink i L →
        φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i) ∧
      ∀ x i (c : kˣ), μ x = op ((c : k) •
          monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i)) →
        ∃ c' : kˣ, φ x = (c' : k) • gen v T.gluing.orientationMatrix i := by
  classical
  choose c hc using hval
  obtain ⟨ψ, hψinj, hψ, hψbal⟩ :=
    T.gluing.exists_edgeTorusHom (T.not_transGen_nextCorner hb) v
  obtain ⟨σ, hσ, -⟩ := exists_algEquiv_smul_gen v T.gluing.orientationMatrix c
  have hgen : ∀ i, ψ (σ (gen v T.gluing.orientationMatrix i)) =
      op ((c i : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i)) := fun i => by
    rw [hσ, map_smul, gen, hψ, ← op_smul]
    simp [Pi.single_apply, ite_smul]
  have hinj : Function.Injective (ψ.comp σ.toAlgHom) := hψinj.comp σ.injective
  have hmem : ∀ x, μ x ∈ (ψ.comp σ.toAlgHom).range := fun x => by
    obtain ⟨y, hy⟩ := hψbal _ (hbal x)
    exact ⟨σ.symm y, (congrArg ψ (σ.apply_symm_apply y)).trans (hy.trans (op_unop _))⟩
  let φ := (AlgEquiv.ofInjective (ψ.comp σ.toAlgHom) hinj).symm.toAlgHom.comp
    (μ.codRestrict (ψ.comp σ.toAlgHom).range hmem)
  have hφ : ∀ x, ψ (σ (φ x)) = μ x := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective (ψ.comp σ.toAlgHom) hinj).apply_symm_apply _)
  refine ⟨φ, fun x y h => hμ (by rw [← hφ, ← hφ, h]), fun i L hL => hinj ?_,
    fun x i d hd => ⟨d * (c i)⁻¹, hinj ?_⟩⟩
  · change ψ (σ _) = ψ (σ _)
    rw [hφ, hgen, hc i L hL]
  · change ψ (σ _) = ψ (σ _)
    rw [hφ, hd, map_smul, map_smul, hgen, ← op_smul, smul_smul, ← Units.val_mul,
      inv_mul_cancel_right]

end IdealTriangulation

end Canon
