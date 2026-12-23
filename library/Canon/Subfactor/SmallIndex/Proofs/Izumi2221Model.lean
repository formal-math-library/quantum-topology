import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.ConnectionObjects
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.DualGraph
import Canon.Lemmas.Subfactor.Connection.CatTrace
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Lemmas.Subfactor.TraceFrobenius
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey
import Canon.Subfactor.SmallIndex.Proofs.Izumi2221Duality

/-!
# The subfactor of index `(5 + √21) / 2` with both graphs 2221

The biunitary connection on the two 2221 graphs gives a subfactor of the hyperfinite factor. Its
four even bimodules have the table of 2221, so this graph is the principal and the dual principal
graph; the inclusion is then irreducible, hence extremal, it has the standard invariant of its
dual, and its complex conjugate has another one.

## Main statements

* `SmallIndexSubfactors.exists_izumi2221`: the subfactor with its index and two graphs.
* `SmallIndexSubfactors.exists_izumi2221_chiral`: with self-duality and chirality in addition.
-/

open CategoryTheory MonoidalCategory Limits Subfactor Module

universe u

namespace SmallIndexSubfactors

open Izumi2221

/-- **The 2221 subfactor**: an extremal inclusion of hyperfinite factors of index
`(5 + √21) / 2` both of whose graphs are 2221. -/
theorem exists_izumi2221 :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), M.IsHyperfiniteB ∧ IsExtremal N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + √21) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.izumi2221 ∧
        N.IsDualPrincipalGraph M PointedGraph.izumi2221 := by
  have : Nonempty {v // graph.start v} := ⟨⟨(0 : Fin 8), by decide⟩⟩
  obtain ⟨S⟩ := conn.nonempty_sectorModel isConnected_graph one_lt_β
  have hfin := Connection.finite_hom isConnected_graph
  let _ : MonObj algebraObj := conn.monObj
  have h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1 :=
    S.finrank_unit_hom_eq_one hfin hom_unit_G
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, hyp, hidx₀, Φ, _, _, _, _, _, ⟨em⟩⟩ :=
    SectorModel.exists_subfactor.{u} S hfin h1.le
  have hidx : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal ((5 + √21) / 2) :=
    hidx₀.trans (congrArg ENNReal.ofReal dim_conn_mul_self)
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
    have h2 := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hEτ hb₀ hr
    rw [hidx, h0, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero] at h2
    linarith [Real.sqrt_nonneg 21]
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
  obtain ⟨K', hK', hΦ⟩ := exists_isFrobeniusClass_of_trace hEN hEl hEr b bs hb hbs hc Φ hfin
    (ConnCat.trace graph) (fun _ _ f g => ConnCat.trace_comp_comm graph f g)
    (fun _ _ f hf => ConnCat.exists_trace_comp_ne_zero graph f hf) algebraObj ⟨em⟩
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  obtain ⟨T, hT⟩ :=
    exists_evenObjects_of_functor hEN hEl hEr b bs hb hbs Φ hNN hTN hc hK' hΦ em h1
  -- the relative commutant
  have hrel := exists_eq_smul_one_of_finrank_unit_hom ((bounds_map Φ em h1).hom_unit_G)
  have hirr : IsIrreducible N R := by
    refine ⟨hNR, fun x hx hxN => ?_⟩
    obtain ⟨c, hc⟩ := hrel ⟨x, hx⟩ fun a ha => Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ ha)
    exact ⟨c, congrArg Subtype.val hc⟩
  have hP : VonNeumannAlgebra.IsPrincipalGraph N R PointedGraph.izumi2221 :=
    ⟨hN, hR, hNR, htop, isPrincipalGraph_izumi2221 hEN hEl hEr b bs hb hbs hNN hNT hK hT⟩
  have hD : VonNeumannAlgebra.IsDualPrincipalGraph N R PointedGraph.izumi2221 :=
    ⟨hN, hR, hNR, htop, isDualPrincipalGraph_izumi2221 hEN hEl hEr b bs hb hbs hTN hTT
      (fun z hz => hrel z fun a _ => hz a) hK hT⟩
  exact ⟨H, _, _, _, N, R, hyp, isExtremal_of_isIrreducible hirr hN hR htop, hidx, hP, hD⟩

/-- **The 2221 subfactor is self-dual and chiral**: it has the standard invariant of its dual and
a complex conjugate with another one. -/
theorem exists_izumi2221_chiral :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + √21) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.izumi2221 ∧
        N.IsDualPrincipalGraph M PointedGraph.izumi2221 ∧
        HaveDualStandardInvariants N M N M ∧
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
          (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K)
          (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
          IsComplexConjugateVia N M P Q θ ∧ ¬ HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨H, _, _, _, N, M, -, hext, hidx, hΓ, hΓ'⟩ := exists_izumi2221.{u}
  obtain ⟨hsd, hcc⟩ := exists_selfDual_chiral_izumi2221 hext hidx hΓ hΓ'
  exact ⟨H, _, _, _, N, M, hext, hidx, hΓ, hΓ', hsd, hcc⟩

end SmallIndexSubfactors
