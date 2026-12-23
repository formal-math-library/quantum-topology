import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.CentralHom
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupConnection
import Canon.Lemmas.Subfactor.Connection.CatTrace
import Canon.Lemmas.Subfactor.Connection.Count
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Lemmas.Subfactor.TraceFrobenius
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey
import Canon.Subfactor.SmallIndex.Proofs.ExistingModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.BoxDims

/-!
# The subfactor of a connection with box dimensions read in its category

A biunitary connection `α` of a connected graph in which the unit meets `α ᾱ` at most once at one
vertex gives an irreducible subfactor of index `dim α ^ 2`. What holds, for every full faithful
monoidal functor from the connections of the graph to a Frobenius class of its bimodules, of the
numbers of morphisms from the unit to the powers of the generator holds of the dimensions of the
algebras `A 0 k` of its standard invariant.

## Main statement

* `FarTopology.Subfactor.exists_subfactor_of_connection_dims`
-/

open CategoryTheory MonoidalCategory Limits Subfactor SmallIndexSubfactors Module

universe u

namespace FarTopology.Subfactor

/-- **The subfactor of a connection**, with its box dimensions recognised in the category. -/
theorem exists_subfactor_of_connection_dims {K L : StringGraph} (α : Connection K L)
    (hK : K.IsConnected) (hβ : 1 < K.β) [Nonempty {x // K.start x}] (o : K.V)
    (hle : ∑ x, Connection.count (K := K) (L := K) (α.comp α.dual) o x *
      Connection.count (K := K) (L := K) (Connection.one K) o x ≤ 1) (P : (ℕ → ℕ) → Prop)
    (hdims : ∀ {M : Type u} [Ring M] [Algebra ℂ M] [Nontrivial M] {N : Subalgebra ℂ M}
      {E : M →ₗ[ℂ] M} (_ : ∀ x, E x ∈ N) (_ : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
      (_ : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (n : ℕ) (b bs : Fin n → M)
      (_ : ∀ x, ∑ j, b j * E (bs j * x) = x) (_ : ∀ x, ∑ j, E (x * b j) * bs j = x)
      (_ : TensorPowerSucc.IsSchurSemisimple N N N) (_ : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
      (_ : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
      {K' : ObjectProperty (BimodCatB ℂ ↥N)}
      (_ : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
      (Φ : ConnCat K ⥤ BimodCatB ℂ ↥N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
      [Φ.Faithful] (_ : ∀ γ, K' (Φ.obj γ))
      (_ : Φ.obj (connSquare α) ≅ inclusionBimodule N)
      (_ : finrank ℂ (𝟙_ (ConnCat K) ⟶ (connSquare α)) = 1),
      P fun k => finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶
        (fun Y : BimodCatB ℂ ↥N => inclusionBimodule N ⊗ Y)^[k + 1] (𝟙_ (BimodCatB ℂ ↥N)))) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N R : VonNeumannAlgebra H), N.IsIIOneFactor ∧ R.IsIIOneFactor ∧
        IsIrreducible N R ∧
        VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (α.dim * α.dim) ∧
        ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant N R G →
          P fun k => finrank ℂ (G.alg 0 (k + 1)) := by
  obtain ⟨S⟩ := α.nonempty_sectorModel hK hβ
  let _ : MonObj ((connSquare α)) := α.monObj
  have h1 : finrank ℂ (𝟙_ (ConnCat K) ⟶ (connSquare α)) = 1 :=
    S.finrank_unit_hom_eq_one (Connection.finite_hom hK)
      ((Connection.finrank_hom_le_sum_count hK _ _ o).trans hle)
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, -, hidx, Φ, _, _, _, _, _, ⟨em⟩⟩ :=
    SectorModel.exists_subfactor.{u} S (Connection.finite_hom hK) h1.le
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
    exact absurd h1 (not_le.2 (mul_pos α.dim_pos α.dim_pos))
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
    (Connection.finite_hom hK) (ConnCat.trace K)
    (fun _ _ f g => ConnCat.trace_comp_comm K f g)
    (fun _ _ f hf => ConnCat.exists_trace_comp_ne_zero K f hf) ((connSquare α)) ⟨em⟩
  -- the relative commutant
  have hhom : finrank ℂ (𝟙_ _ ⟶ inclusionBimodule
      (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)) = 1 :=
    (Linear.homCongr ℂ (Functor.Monoidal.εIso Φ).symm em).finrank_eq.symm.trans
      ((LinearEquiv.ofBijective
        (Functor.mapLinearMap ℂ Φ (X := 𝟙_ (ConnCat K)) (Y := (connSquare α)))
        ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm.trans h1)
  have hrel := exists_eq_smul_one_of_finrank_unit_hom hhom
  have hirr : IsIrreducible N R := by
    refine ⟨hNR, fun x hx hxN => ?_⟩
    obtain ⟨c, hc⟩ := hrel ⟨x, hx⟩ fun a ha => Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ ha)
    exact ⟨c, congrArg Subtype.val hc⟩
  refine ⟨H, _, _, _, N, R, hN, hR, hirr, hidx, fun 𝔄 _ _ _ _ G hG => ?_⟩
  have key : (fun k => finrank ℂ (G.alg 0 (k + 1))) = fun k => finrank ℂ (𝟙_ (BimodCatB ℂ _) ⟶
      (fun Y : BimodCatB ℂ ↥(Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) =>
        inclusionBimodule (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) ⊗ Y)^[k + 1]
        (𝟙_ (BimodCatB ℂ _))) :=
    funext fun k => (finrank_alg_succ_eq_finrank_central hG AlgEquiv.refl (fun _ => Iff.rfl)
      k).trans (finrank_central_eq_finrank_hom_iterate _ k)
  rw [key]
  exact hdims hEN hEl hEr n b bs hb hbs hNN hTN hc hK' Φ hΦ em h1

end FarTopology.Subfactor
