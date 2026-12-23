import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.EvenUnitary
import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.RankTwo
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedKill

/-!
# Index up to `21 / 4`: closed states with two even vertices

The even bimodules of an inclusion of finite depth with two even vertices are a unitary fusion
category of rank two, so both weights are below `2`, whereas the vertex at depth `2` has weight
`[M : N] - 1`. So no closed state with two even vertices occurs above index `3`.

## Main definitions

* `FarTopology.Subfactor.twoEvenDead`: the test.

## Main results

* `FarTopology.Subfactor.traceWeight_lt_two_of_card_even_eq_two`
* `FarTopology.Subfactor.settles_of_twoEvenDead`: such a state is settled.
-/

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

open CategoryTheory Subfactor Subfactor.Gap SmallIndexSubfactors
open SmallIndexSubfactors.Enumeration

universe u v w

namespace FarTopology.Subfactor

section Tower

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The even bimodules of the base of a tower, when they form a fusion category, are equivalent
to a C*-fusion category. -/
theorem exists_isCStarFusion_isTensorEquivalent_baseLevel (hJ : IsJonesTower N M T e tr)
    [TensorCat.IsFusion ℂ (EvenBimod (baseLevel T))] :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U)
      (_ : TensorCat.IsCStarFusion U),
      TensorCat.IsTensorEquivalent ℂ U (EvenBimod (baseLevel T)) := by
  obtain ⟨hN, hM, hNM, hidx, -, -, -, -, -, ι, hι, -⟩ := hJ
  obtain ⟨τ, E₀, n, b₀, r, -, -, hE₀star, -, -, -, E, b, bs, tr₁, hE, hbc, hbsc, -, hEN, -, hEr,
    hb, -, -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have : IsStarDefinite ↥(T 1) := ⟨fun {κ} _ a h i => ι.symm.injective <| by
    rw [map_zero]
    refine Subtype.ext (IsStarDefinite.eq_zero_of_sum_star_mul_self
      (fun j => ((ι.symm (a j) : M.toStarSubalgebra) : H →L[ℂ] H)) ?_ i)
    have h' := congrArg (fun x : T 1 => ((ι.symm x : M.toStarSubalgebra) : H →L[ℂ] H)) h
    simpa [map_sum, map_mul, map_star] using h'⟩
  let φ : ↥M.toSubalgebra ≃ₐ[ℂ] T 1 := ι.toAlgEquiv
  have hφ : ∀ x, φ x ∈ baseLevel T ↔ x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :=
    fun x => hι x
  have hφ' : ∀ y, y ∈ baseLevel T ↔
      φ.symm y ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra := fun y => by
    rw [← hφ, φ.apply_symm_apply]
  refine exists_isCStarFusion_isTensorEquivalent_evenBimod (fun a ha => star_mem (s := T 0) ha)
    (E := φ.toLinearMap ∘ₗ E ∘ₗ φ.symm.toLinearMap) (fun x => (hφ _).2 (hEN _))
    (fun a ha x => ?_) (fun x => ?_) (fun j => φ (b j)) fun x => φ.symm.injective ?_
  · change φ (E (φ.symm (x * a))) = φ (E (φ.symm x)) * a
    rw [map_mul, hEr _ ((hφ' a).1 ha), map_mul, φ.apply_symm_apply]
  · let y : ↥M.toSubalgebra := φ.symm x
    have h1 : φ.symm (star x) =
        (⟨star (y : H →L[ℂ] H), star_mem (s := M) y.2⟩ : ↥M.toSubalgebra) :=
      map_star ι.symm x
    have h2 : E (⟨star (y : H →L[ℂ] H), star_mem (s := M) y.2⟩ : ↥M.toSubalgebra) =
        ⟨star (E y : H →L[ℂ] H), star_mem (s := M) (E y).2⟩ :=
      Subtype.ext ((hE _).trans ((hE₀star y y.2).trans (congrArg star (hE y).symm)))
    change φ (E (φ.symm (star x))) = star (φ (E y))
    rw [h1, h2]
    exact map_star ι (E y)
  · rw [map_sum]
    conv_rhs => rw [← hb (φ.symm x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change φ.symm (φ (b j) * φ (E (φ.symm (star (φ (b j)) * x)))) = _
    have h3 : star (φ (b j)) = φ (bs j) := (map_star ι (b j)).symm.trans
      (congrArg φ (Subtype.ext ((congrArg star (hbc j)).trans (hbsc j).symm)))
    rw [h3, map_mul, φ.symm_apply_apply, φ.symm_apply_apply, map_mul, φ.symm_apply_apply]

end Tower

/-- **Two even vertices force small weights.** In the lattice of an inclusion with finitely
many vertices, two of them at even depth, these weights are below `2`. -/
theorem traceWeight_lt_two_of_card_even_eq_two {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} {𝔄 : Type w} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) [Fintype L.PrincipalVertex]
    (h2 : (Finset.univ.filter fun v : L.PrincipalVertex => Even v.1).card = 2)
    {v : L.PrincipalVertex} (hv : Even v.1) : L.traceWeight v < 2 := by
  classical
  obtain ⟨B, _, _, _, _, T, e, tr, hT, hfus, Z, hsimple, hinj, hsurj, hFP⟩ :=
    exists_tower_simples_evenBimod h
  have := hfus
  have := hsimple
  obtain ⟨U, _, _, _, _, _, _, _, hU⟩ := exists_isCStarFusion_isTensorEquivalent_baseLevel hT
  have hrank : TensorCat.rank (EvenBimod (baseLevel T)) = 2 := by
    rw [TensorCat.rank, ← Nat.card_congr (TensorCat.SimpleClass.equivOfComplete Z hinj hsurj),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h2
  have hlt := FPdim_lt_two_of_isTensorEquivalent hU hrank (Z ⟨v, hv⟩)
  rwa [hFP] at hlt

/-- The test for a closed state whose graph has two even vertices. -/
def twoEvenDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r && Nat.ble r 3 && endsEmpty (s.map LevelUnits.leftRows) &&
    ((pieceLabels (s.map LevelUnits.leftRows)).getD 0 (1, 0)).1 == 0 &&
    (evenPositions (s.map LevelUnits.leftRows)).length == 2

/-- **A closed state with two even vertices is settled.** -/
theorem settles_of_twoEvenDead {r : ℕ} {s : List LevelUnits} (hs : twoEvenDead r s = true) :
    Settles.{v} r s := by
  classical
  simp only [twoEvenDead, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨hr2, hr3⟩, hend⟩, hbase⟩, hlen⟩ := hs
  refine settles_of_false fun 𝔄 _ _ _ _ L hst hR h5 _ m c c' lv lv' _ hmr hc hc' _ h => ?_
  obtain rfl : m = 0 := hmr.resolve_right (by omega)
  have hG := L.isGraded_wgraph hst
  have hcr : L.wgraph.IsChainOf (r + 1) c := by simpa using hc
  have hc1 : L.wgraph.IsChainOf (0 + 1) c :=
    ⟨fun k hk => hcr.1 k (by omega), fun k hk => hcr.2 k (by omega)⟩
  have hc1' : L.dual.wgraph.IsChainOf (0 + 1) c' :=
    ⟨fun k hk => hc'.1 k (by omega), fun k hk => hc'.2 k (by omega)⟩
  obtain ⟨φ, hdep, -, -⟩ := exists_equiv_of_closedState hst h hc1 hc1'
    (T := s.map LevelUnits.leftRows) (by simp [chainState]) hend hbase
  let _ : Fintype L.PrincipalVertex := Fintype.ofEquiv _ φ
  have hcard : (Finset.univ.filter fun v : L.PrincipalVertex => Even v.1).card = 2 := by
    have h1 : (Finset.univ.filter fun i => Even (L.wgraph.depth (φ i))).card = 2 := by
      rw [← hlen, ← Multiset.coe_card (evenPositions _),
        ← map_val_filter_even_eq (List.length_map _).symm _ hdep, Multiset.card_map]
      rfl
    rw [← h1]
    exact (Finset.card_equiv φ fun i => by simp; rfl).symm
  obtain ⟨K, _, _, _, P, Q, -, -, hPQ⟩ := hR
  have hd2 : L.wgraph.depth (c 2) = 2 := (hcr.1 2 (by omega)).1
  have hlt : L.wgraph.wt (c 2) < 2 :=
    traceWeight_lt_two_of_card_even_eq_two hPQ hcard
      (show Even (L.wgraph.depth (c 2)) by rw [hd2]; exact even_two)
  rw [hG.wt_chain_eq_cheb hcr 2 (by omega), GapArithmetic.cheb_two] at hlt
  linarith

end FarTopology.Subfactor
