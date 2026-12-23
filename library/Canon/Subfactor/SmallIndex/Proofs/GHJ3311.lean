import Canon.Lemmas.SmallIndexSubfactors.GHJ.DualGraph
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.Subfactor.Connection.CatTrace
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Lemmas.Subfactor.TraceFrobenius
import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey

/-!
# Proof of the existence of the 3311 subfactor of index `3 + √3`

The connection from `A₁₁` to `E₆` gives an irreducible subfactor of a hyperfinite factor of type
II₁ of index `3 + √3`. It is extremal and both its principal graphs are 3311.

## Main statement

* `SmallIndexSubfactors.exists_ghj3311`: the subfactor and its properties.
-/

open CategoryTheory MonoidalCategory Subfactor Module

namespace SmallIndexSubfactors

universe u

namespace GHJ

/-- The dimension of the algebra object is `3 + √3`. -/
theorem dim_algebraObj : connection.dim * connection.dual.dim = 3 + √3 := by
  change dimension * dimension = _
  rw [dimension, Real.mul_self_sqrt (value_pos (by decide)).le, value_apply]
  push_cast
  ring

/-- The algebra object contains the unit once. -/
theorem finrank_unit_hom_algebraObj :
    finrank ℂ (𝟙_ (ConnCat source) ⟶ algebraObj) = 1 := by
  simp [finrank_hom_eq_sum_row, row_tensorUnit, row_algebraObj]

end GHJ

open GHJ

/-- **The subfactor of Goodman, de la Harpe and Jones of index `3 + √3`.** -/
theorem exists_ghj3311 :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        IsIrreducible N M ∧ IsExtremal N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √3) ∧
        VonNeumannAlgebra.IsPrincipalGraph N M PointedGraph.ghj3311 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph N M PointedGraph.ghj3311 := by
  obtain ⟨S⟩ := connection.nonempty_sectorModel isConnected_source eigenvalue_bounds.1
  let _ : MonObj algebraObj := connection.monObj
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, hyp, hidx₀, Φ, _, _, _, _, _, ⟨em⟩⟩ :=
    SectorModel.exists_subfactor.{u} S finite_hom finrank_unit_hom_algebraObj.le
  have hidx : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (3 + √3) :=
    hidx₀.trans (congrArg ENNReal.ofReal dim_algebraObj)
  have htop : VonNeumannAlgebra.jonesIndex N R ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofReal_ne_top
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨n, b₀, hb₀⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hR.1 hNR hτ htop
  have hE := hτ.isExpectation_traceExpectation hNR
  have hEτ : ∀ x ∈ R, τ (VonNeumannAlgebra.traceExpectation N τ x) = τ x := fun x hx =>
    hτ.traceExpectation_trace hNR hx
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb₀.exists_sum_eq_smul_one hR.1 hE
  have hr0 : (r : ℝ) ≠ 0 := fun h0 => by
    have h1 := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hEτ hb₀ hr
    rw [hidx, h0, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero] at h1
    linarith [Real.sqrt_nonneg 3]
  obtain ⟨E, b, bs, hEN, hEl, hEr, hb, hbs, hNN, hNT, hTN, hTT⟩ :=
    exists_algebraic_data_of_isQuasiBasis N R hN.1 hτ hE hEτ hb₀ hr hr0
  have hM : Nontrivial ↥R.toSubalgebra :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := H →L[ℂ] H) (congrArg Subtype.val h)⟩⟩
  have hc : ∀ z : ↥(Subalgebra.comap R.toSubalgebra.val N.toSubalgebra),
      (∀ a : ↥(Subalgebra.comap R.toSubalgebra.val N.toSubalgebra), a * z = z * a) →
        ∃ c : ℂ, z = c • (1 : ↥(Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)) := by
    intro z hz
    have hzN : ((z : ↥R.toSubalgebra) : H →L[ℂ] H) ∈ N := z.2
    obtain ⟨c, hc⟩ := hN.1 _ hzN (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg =>
      congrArg (fun w : ↥(Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) =>
        ((w : ↥R.toSubalgebra) : H →L[ℂ] H)) (hz ⟨⟨g, hNR hg⟩, hg⟩))
    exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
  obtain ⟨K', hK', hΦ⟩ := exists_isFrobeniusClass_of_trace hEN hEl hEr b bs hb hbs hc Φ finite_hom
    (ConnCat.trace source) (fun _ _ f g => ConnCat.trace_comp_comm source f g)
    (fun _ _ f hf => ConnCat.exists_trace_comp_ne_zero source f hf) algebraObj ⟨em⟩
  obtain ⟨T, hT⟩ := exists_evenObjects hK' Φ hΦ em
  -- the relative commutant
  have h1 : finrank ℂ (𝟙_ _ ⟶ inclusionBimodule
      (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)) = 1 := by
    exact (Linear.homCongr ℂ (Functor.Monoidal.εIso Φ).symm em).finrank_eq.symm.trans
      ((finrank_map_hom Φ _ _).trans
        (by simp [row_tensorUnit, row_algebraObj]))
  have hrel := exists_eq_smul_one_of_finrank_unit_hom h1
  have hirr : IsIrreducible N R := by
    refine ⟨hNR, fun x hx hxN => ?_⟩
    obtain ⟨c, hc⟩ := hrel ⟨x, hx⟩ fun a ha => Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ ha)
    exact ⟨c, congrArg Subtype.val hc⟩
  have hP : VonNeumannAlgebra.IsPrincipalGraph N R PointedGraph.ghj3311 :=
    ⟨hN, hR, hNR, htop,
      isPrincipalGraph_ghj3311 hEN hEl hEr b bs hb hbs hNN hNT hK' hT⟩
  have hD : VonNeumannAlgebra.IsDualPrincipalGraph N R PointedGraph.ghj3311 :=
    ⟨hN, hR, hNR, htop, isDualPrincipalGraph_ghj3311 hEN hEl hEr b bs hb hbs hTN hTT
      (fun z hz => hrel z fun a _ => hz a) hK' hT⟩
  refine ⟨H, _, _, _, N, R, hN, hR, hyp, hirr, isExtremal_of_isIrreducible hirr hN hR htop,
    hidx, hP, hD⟩

end SmallIndexSubfactors
