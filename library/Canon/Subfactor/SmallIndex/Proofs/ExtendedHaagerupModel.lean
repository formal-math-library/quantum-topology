import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.DualGraph
import Canon.Lemmas.SmallIndexSubfactors.IndexValues
import Canon.Lemmas.Subfactor.Connection.CatTrace
import Canon.Lemmas.Subfactor.Connection.Count
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Lemmas.Subfactor.TraceFrobenius
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey
import Canon.Subfactor.SmallIndex.Proofs.ExtendedHaagerupSelfDual

/-!
# The extended Haagerup subfactor from a connection

A biunitary connection of dimension squared the extended Haagerup index, whose product with its
conjugate contains the unit once and generates eight objects with the extended Haagerup table,
gives an extremal subfactor of this index with the extended Haagerup pair of graphs that is not
self-dual.

## Main statement

* `SmallIndexSubfactors.exists_extendedHaagerup_of_connection`
-/

open CategoryTheory MonoidalCategory Limits Subfactor Module

universe u

namespace SmallIndexSubfactors

open ExtendedHaagerup

/-- **The extended Haagerup subfactor from a connection and its eight objects.** -/
theorem exists_extendedHaagerup_of_connection {K L : StringGraph} (α : Connection K L)
    (hK : K.IsConnected) (hβ : 1 < K.β) [Nonempty {v // K.start v}]
    (hdim : α.dim * α.dual.dim = 8 / 3 + 2 / 3 *
      (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re)
    (h1 : finrank ℂ (𝟙_ (ConnCat K) ⟶ (show ConnCat K from α.comp α.dual)) = 1)
    (hobj : ∀ {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear ℂ C]
      [MonoidalCategory C] [HasBinaryBiproducts C] {K' : ObjectProperty C} {G : C}
      (Φ : ConnCat K ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful],
      K'.IsFrobeniusClass ℂ G → (∀ d, K' (Φ.obj d)) →
        (Φ.obj (show ConnCat K from α.comp α.dual) ≅ G) → ∃ T, IsEvenObjects K' G T) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        N.IsPrincipalGraph M PointedGraph.extendedHaagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.extendedHaagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨S⟩ := α.nonempty_sectorModel hK hβ
  let a : ConnCat K := α.comp α.dual
  let _ : MonObj a := α.monObj
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, -, hidx₀, Φ, _, _, _, _, _, ⟨em⟩⟩ :=
    SectorModel.exists_subfactor.{u} S (Connection.finite_hom hK) h1.le
  have hidx : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (8 / 3 + 2 / 3 *
      (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) :=
    hidx₀.trans (congrArg ENNReal.ofReal hdim)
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
    linarith [extendedHaagerup_index_bounds.1]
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
  obtain ⟨K', hK', hΦ⟩ := exists_isFrobeniusClass_of_trace hEN hEl hEr b bs hb hbs hc Φ
    (Connection.finite_hom hK) (ConnCat.trace K) (fun _ _ f g => ConnCat.trace_comp_comm K f g)
    (fun _ _ f hf => ConnCat.exists_trace_comp_ne_zero K f hf) a ⟨em⟩
  obtain ⟨T, hT⟩ := hobj Φ hK' hΦ em
  -- the relative commutant
  have hhom : finrank ℂ (𝟙_ _ ⟶ inclusionBimodule
      (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)) = 1 :=
    (Linear.homCongr ℂ (Functor.Monoidal.εIso Φ).symm em).finrank_eq.symm.trans
      ((LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := 𝟙_ (ConnCat K)) (Y := a))
        ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm.trans h1)
  have hrel := exists_eq_smul_one_of_finrank_unit_hom hhom
  have hirr : IsIrreducible N R := by
    refine ⟨hNR, fun x hx hxN => ?_⟩
    obtain ⟨c, hc⟩ := hrel ⟨x, hx⟩ fun a ha => Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ ha)
    exact ⟨c, congrArg Subtype.val hc⟩
  have hP : VonNeumannAlgebra.IsPrincipalGraph N R PointedGraph.extendedHaagerup :=
    ⟨hN, hR, hNR, htop,
      isPrincipalGraph_extendedHaagerup hEN hEl hEr b bs hb hbs hNN hNT hK' hT⟩
  have hD : VonNeumannAlgebra.IsDualPrincipalGraph N R PointedGraph.extendedHaagerupDual :=
    ⟨hN, hR, hNR, htop, isDualPrincipalGraph_extendedHaagerupDual hEN hEl hEr b bs hb hbs hTN hTT
      (fun z hz => hrel z fun a _ => hz a) hK' hT⟩
  exact ⟨H, _, _, _, N, R, isExtremal_of_isIrreducible hirr hN hR htop, hidx, hP, hD,
    not_haveDual_self_extendedHaagerup hP hD⟩

end SmallIndexSubfactors
