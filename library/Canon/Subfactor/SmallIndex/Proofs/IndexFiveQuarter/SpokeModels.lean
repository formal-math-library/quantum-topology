import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.Bounds
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.DualGraph
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.ForkedGraph
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Bounds
import Canon.Subfactor.SmallIndex.Proofs.ExistingModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ConnectionSubfactor
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# The spoke subfactors of the groups of order four

The connection `α` of the graph with four arms of length three, with the flat fields that make
`α ᾱ` the generator of a near group, gives for each group of order four an irreducible subfactor
of index `3 + √5` with the spoke graph as principal graph. For the Klein group the dual principal
graph is the spoke graph again; for the cyclic group it is the forked graph with eleven vertices.

## Main statements

* `FarTopology.Subfactor.exists_kleinSpoke`
* `FarTopology.Subfactor.exists_cyclicSpoke`
-/

open CategoryTheory MonoidalCategory Module Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

/-- **The subfactor of a near-group connection**: an irreducible inclusion of factors of type II₁
of index the square of the dimension, with its two graphs. -/
theorem exists_groupSpokeSubfactor {ι : Type} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {K L : StringGraph} (α : Connection K L) (hK : K.IsConnected) (hβ : 1 < K.β)
    [Nonempty {x // K.start x}] (o : K.V)
    (hle : ∑ x, Connection.count (K := K) (L := K) (α.comp α.dual) o x *
      Connection.count (K := K) (L := K) (Connection.one K) o x ≤ 1)
    (S₀ : ι → ConnCat K)
    (hB : finrank ℂ (𝟙_ (ConnCat K) ⟶ connSquare α) = 1 → GroupBounds ι (connSquare α) S₀)
    {V : Type} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop) (v : ι ⊕ Unit ≃ {w // ev w})
    (hsums : InducedSums ι fun i j => ∑ x, Γ.adj (v i).1 x * Γ.adj (v j).1 x)
    (hbip : ∀ w w', Γ.adj w w' ≠ 0 → (ev w ↔ ¬ ev w'))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {w // ev w} → ℕ), (∀ j, ∃ w, e j w ≠ 0) →
      (∀ w w', ∑ j, e j w * e j w' = ∑ x, Γ.adj w x * Γ.adj w' x) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j w, e j w = Γ.adj (σ j) w)
    (hkey : ∀ w, ¬ ev w → (∀ x : {w // ev w}, x ≠ v (.inl 0) → Γ.adj w x = 0) → w = Γ.base) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (α.dim * α.dim) ∧
        N.IsPrincipalGraph M (spokeGraph ι) ∧ N.IsDualPrincipalGraph M Γ :=
  exists_subfactor_of_connection α hK hβ o hle (spokeGraph ι) Γ
    fun {M} _ _ {N _} hEN hEl hEr n b bs hb hbs hNN hNT hTN hTT hZ K' hK' Φ _ _ _ _ _ hΦ em
        h1 => by
      have : Nontrivial M := not_subsingleton_iff_nontrivial.1 fun _ => by
        have h := ((hB h1).map Φ em).hom_unit_G
        have : Subsingleton (𝟙_ (BimodCatB ℂ ↥N) ⟶ inclusionBimodule N) :=
          ⟨fun f g => ModuleCat.hom_ext (N := (inclusionBimodule N).toModuleCat)
            (LinearMap.ext fun x =>
              (inclusionBimodule.equiv N).symm.injective (Subsingleton.elim _ _))⟩
        rw [finrank_zero_of_subsingleton] at h
        exact zero_ne_one h
      obtain ⟨T, hT⟩ := ((hB h1).map Φ em).exists_evenObjects hEN hEl hEr b bs hb hbs hK'
        (fun _ => hΦ _) hNN hTN
      have hK₀ := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN fun z hz =>
        (exists_eq_smul_one_of_finrank_unit_hom ((hB h1).map Φ em).hom_unit_G z.1 fun a ha =>
          congrArg Subtype.val (hz ⟨a, ha⟩)).imp fun _ hw => Subtype.ext hw
      exact ⟨hT.isPrincipalGraph_spokeGraph hEN hEl hEr b bs hb hbs hNN hNT hK₀,
        hT.isDualPrincipalGraph hEN hEl hEr b bs hb hbs hTN hTT hZ hK₀ Γ ev v hsums hbip hrigid
          hkey⟩

/-- The number `4` is at most `3 + √5`. -/
theorem four_le_three_add_sqrt_five : (4 : ENNReal) ≤ ENNReal.ofReal (3 + √5) := by
  rw [show (4 : ENNReal) = ENNReal.ofReal 4 by rw [ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5])

/-- **The subfactor `3^(ℤ/2×ℤ/2)`**: an irreducible inclusion of index `3 + √5` with the spoke
graph of four arms of length three on both sides, not Temperley–Lieb–Jones. -/
theorem exists_kleinSpoke :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        ¬ IsTemperleyLiebJones N M ∧ N.IsPrincipalGraph M (spokeGraph (ZMod 2 × ZMod 2)) ∧
        N.IsDualPrincipalGraph M (spokeGraph (ZMod 2 × ZMod 2)) := by
  have : Nonempty {x // Klein.graph.start x} := ⟨⟨Klein.base, by decide +kernel⟩⟩
  obtain ⟨H, _, _, _, N, M, hN, hM, hirr, hidx₀, hP, hD⟩ :=
    exists_groupSpokeSubfactor.{u} Klein.conn Klein.isConnected_graph Klein.one_lt_β Klein.base
      Klein.unit_count_le _ Klein.groupBounds (spokeGraph (ZMod 2 × ZMod 2))
      (fun w => spokeEven w = false) spokeOddEquiv
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      (fun w w' h => by
        have := spokeGraph_bipartite w w' h
        simp only [← Bool.not_eq_true]
        tauto)
      (spokeGraph_rigid_odd (by decide)) spokeGraph_base_unique
  have hidx := hidx₀.trans (congrArg ENNReal.ofReal Klein.dim_mul_self)
  exact ⟨H, _, _, _, N, M, hN, hM, hirr, hidx,
    not_isTemperleyLiebJones_of_finite_principalGraph hP (hidx ▸ four_le_three_add_sqrt_five),
    hP, hD⟩

/-- **The subfactor `3^(ℤ/4)`**: an irreducible inclusion of index `3 + √5` with the spoke graph
as principal and the forked graph as dual principal graph, not Temperley–Lieb–Jones. -/
theorem exists_cyclicSpoke :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        ¬ IsTemperleyLiebJones N M ∧ N.IsPrincipalGraph M (spokeGraph (ZMod 4)) ∧
        N.IsDualPrincipalGraph M forkedGraph := by
  have : Nonempty {x // Cyclic.graph.start x} := ⟨⟨Cyclic.base, by decide +kernel⟩⟩
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  obtain ⟨H, _, _, _, N, M, hN, hM, hirr, hidx₀, hP, hD⟩ :=
    exists_groupSpokeSubfactor.{u} Cyclic.conn Cyclic.isConnected_graph Cyclic.one_lt_β
      Cyclic.base Cyclic.unit_count_le _ Cyclic.groupBounds forkedGraph
      (fun w => forkedOdd w = true) forkedOddEquiv
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ forkedGraph_bipartite
      forkedGraph_rigid_odd forkedGraph_base_unique
  have hidx := hidx₀.trans (congrArg ENNReal.ofReal Cyclic.dim_mul_self)
  exact ⟨H, _, _, _, N, M, hN, hM, hirr, hidx,
    not_isTemperleyLiebJones_of_finite_principalGraph hP (hidx ▸ four_le_three_add_sqrt_five),
    hP, hD⟩

end FarTopology.Subfactor
