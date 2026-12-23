/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.CatalanWalks
import Canon.Lemmas.SmallIndexSubfactors.Foundations.InducedSummand
import Canon.Lemmas.SmallIndexSubfactors.SuThree.Counts
import Canon.Lemmas.Subfactor.Connection.CatTrace
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.HaagerupDual
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Lemmas.Subfactor.TraceFrobenius
import Canon.Subfactor.ADE.Proofs.BimodPowerHom
import Canon.Subfactor.ADE.Proofs.ConnectionSubfactor
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey
import Canon.Subfactor.SmallIndex.Proofs.TemperleyLiebJones
import Canon.Subfactor.Witnesses.AlgebraicData

/-!
# The `su(3)₄` model of index `sin² (3π/7) / sin² (π/7)`

The connection of the `su(3)₄` graph gives an irreducible subfactor of index
`sin² (3π/7) / sin² (π/7)`, about `5.049`, with `A 0 2` of dimension two.
It is not Temperley–Lieb–Jones: otherwise the induced complement of the unit would have one
simple summand besides the induced unit, and then `α ᾱ α` would map to `ᾱ`.

## Main statement

* `SmallIndexSubfactors.exists_suThree`
-/

open CategoryTheory MonoidalCategory Limits Subfactor Module
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

universe v u

namespace SmallIndexSubfactors

open SuThree

section Map

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
  (Φ : ConnCat graph ⥤ C) [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

/-- A full faithful functor keeps the numbers of morphisms, up to isomorphisms of the images. -/
private theorem finrank_hom_image {d d' : ConnCat graph} {A B : C} (eA : Φ.obj d ≅ A)
    (eB : Φ.obj d' ≅ B) : finrank ℂ (A ⟶ B) = finrank ℂ (d ⟶ d') := by
  rw [← finrank_hom_congr (k := ℂ) eA eB]
  exact (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := d) (Y := d'))
    ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm

end Map

/-- The morphisms from `G ⊗ G` to `ᾱ` are as many as those from `G ⊗ G` to `α`. -/
private theorem finrank_hom_sq_dual :
    finrank ℂ (algebraObj ⊗ algebraObj ⟶ connDual connObj) =
      finrank ℂ (algebraObj ⊗ algebraObj ⟶ connObj) := by
  obtain ⟨e₁⟩ := nonempty_connDual_tensor_iso algebraObj algebraObj
  obtain ⟨e₂⟩ := nonempty_connDual_comp_dual_iso conn
  let e : connDual (algebraObj ⊗ algebraObj) ≅ algebraObj ⊗ algebraObj :=
    e₁ ≪≫ MonoidalCategory.tensorIso e₂ e₂
  rw [finrank_hom_comm isConnected_graph, finrank_hom_congr (k := ℂ) (Iso.refl _) e.symm,
    finrank_hom_connDual isConnected_graph]

section Bimodules

variable {M : Type u} [Ring M] [Algebra ℂ M] [Nontrivial M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (Φ : ConnCat graph ⥤ BimodCatB ℂ ↥N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
  [Φ.Faithful]

include hEN hEl hEr hb hbs

/-- The numbers of morphisms of the bimodule of the connection: one from the unit, two
endomorphisms, and not five from the square to the bimodule. -/
private theorem finrank_hom_of_functor (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {K' : ObjectProperty (BimodCatB ℂ ↥N)} (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hΦ : ∀ d, K' (Φ.obj d)) (em : Φ.obj algebraObj ≅ inclusionBimodule N)
    (h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1) :
    finrank ℂ (𝟙_ _ ⟶ inclusionBimodule N) = 1 ∧
      finrank ℂ (inclusionBimodule N ⟶ inclusionBimodule N) = 2 ∧
      finrank ℂ (inclusionBimodule N ⊗ inclusionBimodule N ⟶ inclusionBimodule N) ≠ 5 := by
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  let u₀ : Φ.obj (𝟙_ (ConnCat graph)) ≅ 𝟙_ (BimodCatB ℂ ↥N) := (Functor.Monoidal.εIso Φ).symm
  let t {d d' : ConnCat graph} {A B : BimodCatB ℂ ↥N} (eA : Φ.obj d ≅ A) (eB : Φ.obj d' ≅ B) :
      Φ.obj (d ⊗ d') ≅ A ⊗ B :=
    (Functor.Monoidal.μIso Φ _ _).symm ≪≫ MonoidalCategory.tensorIso eA eB
  let G := inclusionBimodule N
  let T := Φ.obj connObj
  let T' := Φ.obj (connDual connObj)
  have hG1 : finrank ℂ (𝟙_ _ ⟶ G) = 1 := (finrank_hom_image Φ u₀ em).trans h1
  have hG2 : finrank ℂ (G ⟶ G) ≤ 2 := (finrank_hom_image Φ em em).trans_le hom_G_G
  have hGT : finrank ℂ (G ⟶ T) = 0 := (finrank_hom_image Φ em (Iso.refl _)).trans hom_G_conn
  have hGT' : finrank ℂ (G ⟶ T') = 0 := (finrank_hom_image Φ em (Iso.refl _)).trans hom_G_dual
  have hGGT : finrank ℂ (G ⊗ G ⟶ T) ≠ 0 := by
    rw [hK'.finrank_comm (hK'.prop_tensor hK'.prop_gen hK'.prop_gen) (hΦ _),
      ← hK'.finrank_tensorRight (hΦ _) hK'.prop_gen,
      finrank_hom_image Φ (t (Iso.refl T) em) em]
    exact hom_conn_G_G
  have hGGT' : finrank ℂ (G ⊗ G ⟶ T') ≠ 0 := by
    rw [finrank_hom_image Φ (t em em) (Iso.refl T'), finrank_hom_sq_dual,
      ← finrank_hom_image Φ (t em em) (Iso.refl T)]
    exact hGGT
  -- `α` and `ᾱ` are summands of the square of `M`
  have heven : ∀ d, K' (Φ.obj d) → finrank ℂ (Φ.obj d ⟶ Φ.obj d) ≤ 1 →
      finrank ℂ (G ⊗ G ⟶ Φ.obj d) ≠ 0 → IsEvenBimodule N (Φ.obj d) := by
    intro d hd hle hne
    have hGG := hK'.prop_tensor hK'.prop_gen hK'.prop_gen
    have hne' : finrank ℂ (Φ.obj d ⟶ G ⊗ G) ≠ 0 := by rwa [hK'.finrank_comm hd hGG]
    have he : finrank ℂ (Φ.obj d ⟶ Φ.obj d) = 1 := by
      by_contra he
      have hz := hK'.isZero_of_finrank_end_eq_zero hd (by omega)
      have : Subsingleton (Φ.obj d ⟶ G ⊗ G) := ⟨fun f g => hz.eq_of_src f g⟩
      exact hne' finrank_zero_of_subsingleton
    obtain ⟨Z, -, ⟨i⟩⟩ := hK'.exists_iso_biprod hd hGG he hne'
    exact ((isEvenBimodule_inclusionBimodule N).tensor
      (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ i.inv, i.hom ≫ biprod.fst, by
        rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]⟩
  have hT := heven connObj (hΦ _)
    ((finrank_hom_image Φ (Iso.refl _) (Iso.refl _)).trans_le hom_conn_conn) hGGT
  have hT' := heven (connDual connObj) (hΦ _)
    ((finrank_hom_image Φ (Iso.refl _) (Iso.refl _)).trans_le hom_dual_dual) hGGT'
  refine ⟨hG1, finrank_end_gen_eq_two hK hG1 hG2 hT hGT hGGT, fun h5 => ?_⟩
  refine finrank_gen_tensor_hom_ne_zero hK (isInduction_inductionTop hTN) hG1 hG2 h5 hT hT'
    hGT hGT' hGGT hGGT' ?_
  exact (finrank_hom_image Φ (t em (Iso.refl T)) (Iso.refl T')).trans hom_G_conn_dual

end Bimodules

/-- **The `su(3)₄` subfactor**: an irreducible inclusion of index
`sin² (3π/7) / sin² (π/7)` in `(5, 21/4]` that is not Temperley–Lieb–Jones, with `A 0 2` of
dimension two in every standard invariant. -/
theorem exists_suThree :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧
        VonNeumannAlgebra.jonesIndex N M =
          ENNReal.ofReal (Real.sin (3 * Real.pi / 7) ^ 2 / Real.sin (Real.pi / 7) ^ 2) ∧
        5 < VonNeumannAlgebra.jonesIndex N M ∧
        VonNeumannAlgebra.jonesIndex N M ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones N M ∧
        ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄),
          IsStandardInvariant N M G → finrank ℂ (G.alg 0 2) = 2 := by
  obtain ⟨S⟩ := conn.nonempty_sectorModel isConnected_graph one_lt_β
  have hfin := Connection.finite_hom isConnected_graph
  let _ : MonObj algebraObj := conn.monObj
  have h1 : finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) = 1 :=
    S.finrank_unit_hom_eq_one hfin hom_unit_G
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, -, hidx₀, Φ, _, _, _, _, _, ⟨em⟩⟩ :=
    SectorModel.exists_subfactor.{u} S hfin h1.le
  have hidx : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (β * β) := hidx₀
  have htop : VonNeumannAlgebra.jonesIndex N R ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hlo, hhi⟩ := β_mul_self_mem
  have h5 : 5 < VonNeumannAlgebra.jonesIndex N R := by
    rw [hidx, show (5 : ENNReal) = ENNReal.ofReal 5 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 hlo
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
    rw [h2, h0, ENNReal.ofReal_zero] at h5
    exact not_lt_bot h5
  obtain ⟨E, b, bs, hEN, hEl, hEr, hb, hbs, hNN, -, hTN, -⟩ :=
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
  let G := inclusionBimodule (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)
  obtain ⟨K', hK', hΦ⟩ := exists_isFrobeniusClass_of_trace hEN hEl hEr b bs hb hbs hc Φ hfin
    (ConnCat.trace graph) (fun _ _ f g => ConnCat.trace_comp_comm graph f g)
    (fun _ _ f hf => ConnCat.exists_trace_comp_ne_zero graph f hf) algebraObj ⟨em⟩
  obtain ⟨hG1, hG2, hGG⟩ :=
    finrank_hom_of_functor hEN hEl hEr b bs hb hbs Φ hNN hTN hc hK' hΦ em h1
  have hrel := exists_eq_smul_one_of_finrank_unit_hom hG1
  have hirr : IsIrreducible N R := by
    refine ⟨hNR, fun x hx hxN => ?_⟩
    obtain ⟨c, hc⟩ := hrel ⟨x, hx⟩ fun a ha => Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ ha)
    exact ⟨c, congrArg Subtype.val hc⟩
  refine ⟨H, _, _, _, N, R, hN, hR, hirr, ?_, h5, ?_, fun hTLJ => ?_, fun 𝔄 _ _ _ _ L hL => ?_⟩
  · rw [hidx, β_eq_sin_div, ← sq, div_pow]
  · rw [hidx]
    exact ENNReal.ofReal_le_ofReal hhi
  · -- five morphisms from the square of `M` to `M`
    have hA := (isTemperleyLiebJones_iff_isPrincipalGraph hN hR hNR htop
      (le_trans (by norm_num) h5.le)).1 hTLJ
    have hcube := finrank_unit_hom_pow_eq_walkCount hN hR hNR htop hA.2.2.2.2
      (k := 3) (by norm_num)
    rw [walkCount_dynkinAInfty_two_mul 3, show catalan 3 = 5 from catalan_three] at hcube
    have hsq : finrank ℂ (G ⊗ G ⟶ G) = 5 := by
      rw [hK'.finrank_comm (hK'.prop_tensor hK'.prop_gen hK'.prop_gen) hK'.prop_gen,
        ← finrank_hom_congr (k := ℂ) (λ_ G) (Iso.refl _),
        hK'.finrank_tensorRight hK'.prop_unit (hK'.prop_tensor hK'.prop_gen hK'.prop_gen)]
      rw [← hcube]
      exact finrank_hom_congr (k := ℂ) (Iso.refl _)
        (MonoidalCategory.whiskerRightIso (MonoidalCategory.whiskerRightIso (λ_ G).symm G) G)
    exact hGG hsq
  · -- two morphisms from `𝟙` to the square of `M`
    obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hR hNR htop
    rw [finrank_alg_eq_walkCount hL hΓ 2]
    have hsq := finrank_unit_hom_pow_eq_walkCount hN hR hNR htop hΓ.2.2.2.2 (k := 2) (by norm_num)
    rw [← hsq]
    simp only [objPow]
    refine (finrank_hom_congr (k := ℂ) (Iso.refl _) (whiskerRightIso (λ_ G) G)).trans ?_
    rw [← hK'.finrank_tensorRight hK'.prop_unit hK'.prop_gen,
      finrank_hom_congr (k := ℂ) (λ_ G) (Iso.refl _)]
    exact hG2

end SmallIndexSubfactors
