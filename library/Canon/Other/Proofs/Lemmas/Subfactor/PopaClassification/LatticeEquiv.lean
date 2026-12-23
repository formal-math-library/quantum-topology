import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# The regions of two towers with isomorphic standard invariants

An isomorphism of the standard invariants of two Jones towers identifies, compatibly and with the
trace, the regions `P₁′ ∩ P_{n+1}` of the two towers and carries `P₂′ ∩ P_{n+1}` onto its
counterpart.

## Main results

* `Canon.Subfactor.JonesTower.exists_regionEquiv`
-/

noncomputable section

open scoped ComplexOrder

universe u v

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {T : N.JonesTower} {L : StandardLambdaLattice}

/-- The algebras of a standard invariant in the union of its tower. -/
theorem IsStandardInvariant.exists_unionMap (h : T.IsStandardInvariant L) :
    ∃ G : ∀ j, L.alg 0 j →⋆ₐ[ℂ] T.Union, (∀ j, Function.Injective (G j)) ∧
      (∀ i j, i ≤ j → G j '' {x | (x : L.Alg) ∈ L.alg i j} = T.commutantRegion i j) ∧
      (∀ j (x : L.alg 0 j), T.unionTr (G j x) = L.tr x) ∧
      ∀ j (x : L.alg 0 j) (y : L.alg 0 (j + 1)), (x : L.Alg) = y → G (j + 1) y = G j x := by
  obtain ⟨-, g, hg, himg, -, htr⟩ := h
  have hinj : ∀ j, Function.Injective (g j) := fun j =>
    (injective_iff_map_eq_zero _).2 fun y hy => by
      by_contra hne
      have h1 := L.tr_star_mul_self_pos (y : L.Alg) fun h0 => hne (Subtype.ext h0)
      rw [show star (y : L.Alg) * y = ((star y * y : L.alg 0 j) : L.Alg) from rfl, ← htr j,
        map_mul, hy, mul_zero, map_zero] at h1
      exact lt_irrefl _ h1
  refine ⟨fun j => (T.toUnion j).comp (g j), fun j x y hxy => hinj j (T.toUnion_injective j hxy),
    fun i j hij => ?_, fun j x => (T.unionTr_toUnion j _).trans (htr j x), fun j x y hxy => ?_⟩
  · refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine (T.toUnion_mem_commutantRegion_iff hij).2 ?_
      rw [← SetLike.mem_coe, ← himg i j hij]
      exact ⟨x, hx, rfl⟩
    · obtain ⟨X, hX, rfl⟩ := (T.mem_commutantRegion hij).1 hz
      rw [← SetLike.mem_coe, ← himg i j hij] at hX
      obtain ⟨x, hx, rfl⟩ := hX
      exact ⟨x, hx, rfl⟩
  · obtain rfl : y = L.rowInclusion j x := Subtype.ext hxy.symm
    show T.toUnion (j + 1) (g (j + 1) (L.rowInclusion j x)) = T.toUnion j (g j x)
    rw [hg, T.toUnion_incl]

/-- Two subalgebras that are images of one algebra under injective homomorphisms, on elements
matched by an isomorphism, are isomorphic. -/
theorem exists_starAlgEquiv_of_image {X X' U U' : Type*} [Ring X] [StarRing X] [Algebra ℂ X]
    [Ring X'] [StarRing X'] [Algebra ℂ X'] [Ring U] [StarRing U] [Algebra ℂ U] [StarModule ℂ U]
    [Ring U'] [StarRing U'] [Algebra ℂ U'] [StarModule ℂ U'] (G : X →⋆ₐ[ℂ] U)
    (hG : Function.Injective G) (G' : X' →⋆ₐ[ℂ] U') (hG' : Function.Injective G')
    (Φ : X →⋆ₐ[ℂ] X') (hΦ : Function.Injective Φ) {s : Set X} {s' : Set X'}
    (hs : Φ '' s = s') {R : StarSubalgebra ℂ U} {R' : StarSubalgebra ℂ U'} (hR : G '' s = R)
    (hR' : G' '' s' = R') :
    ∃ ψ : R ≃⋆ₐ[ℂ] R', ∀ (z : R) (x : X), G x = z → (ψ z : U') = G' (Φ x) := by
  have hlift : ∀ z : R, ∃ x ∈ s, G x = z := fun z => hR.symm.subset z.2
  choose A hAs hA using hlift
  have hAu : ∀ (z : R) (x : X), G x = (z : U) → A z = x := fun z x hx =>
    hG ((hA z).trans hx.symm)
  let Ψ : R →⋆ₐ[ℂ] U' :=
    { toFun := fun z => G' (Φ (A z))
      map_one' := by rw [hAu 1 1 (map_one G), map_one, map_one]
      map_mul' := fun a b => by
        rw [hAu (a * b) (A a * A b) (by rw [map_mul, hA, hA]; rfl), map_mul, map_mul]
      map_zero' := by rw [hAu 0 0 (map_zero G), map_zero, map_zero]
      map_add' := fun a b => by
        rw [hAu (a + b) (A a + A b) (by rw [map_add, hA, hA]; rfl), map_add, map_add]
      commutes' := fun c => by
        rw [hAu _ (algebraMap ℂ X c) (AlgHomClass.commutes G c), AlgHomClass.commutes,
          AlgHomClass.commutes]
      map_star' := fun a => by
        rw [hAu (star a) (star (A a)) (by rw [map_star, hA]; rfl), map_star, map_star] }
  have hmem : ∀ z, Ψ z ∈ R' := fun z =>
    hR'.subset ⟨Φ (A z), hs.subset ⟨A z, hAs z, rfl⟩, rfl⟩
  have hbij : Function.Bijective (Ψ.codRestrict R' hmem) := by
    refine ⟨fun a b hab => Subtype.ext ?_, fun w => ?_⟩
    · have h3 : A a = A b := hΦ (hG' (congrArg Subtype.val hab))
      rw [← hA a, h3, hA b]
    · obtain ⟨y, hy, hyw⟩ := hR'.symm.subset w.2
      obtain ⟨x, hx, rfl⟩ := hs.symm.subset hy
      refine ⟨⟨G x, hR.subset ⟨x, hx, rfl⟩⟩, Subtype.ext ?_⟩
      show G' (Φ (A _)) = (w : U')
      rw [hAu _ x rfl, hyw]
  exact ⟨StarAlgEquiv.ofBijective _ hbij, fun z x hx => congrArg (fun x => G' (Φ x)) (hAu z x hx)⟩

/-- An isomorphism of lattices, on the algebras of the first row. -/
theorem exists_levelMap {L L' : StandardLambdaLattice} (hiso : L.IsIsomorphic L') :
    ∃ Φ : ∀ j, L.alg 0 j →⋆ₐ[ℂ] L'.alg 0 j, (∀ j, Function.Injective (Φ j)) ∧
      (∀ i j, Φ j '' {x : L.alg 0 j | (x : L.Alg) ∈ L.alg i j} =
        {y : L'.alg 0 j | (y : L'.Alg) ∈ L'.alg i j}) ∧
      (∀ j x, L'.tr (Φ j x : L'.Alg) = L.tr x) ∧
      ∀ j (x : L.alg 0 j) (y : L.alg 0 (j + 1)), (x : L.Alg) = y →
        (Φ j x : L'.Alg) = Φ (j + 1) y := by
  obtain ⟨φ, hφ, -, hφtr⟩ := hiso
  have hmem : ∀ i j (x : L.Alg), φ x ∈ L'.alg i j ↔ x ∈ L.alg i j := fun i j x => by
    rw [← SetLike.mem_coe, ← hφ i j, (EquivLike.injective φ).mem_set_image, SetLike.mem_coe]
  refine ⟨fun j => ((φ : L.Alg →⋆ₐ[ℂ] L'.Alg).comp (L.alg 0 j).subtype).codRestrict _
    fun x => (hmem 0 j x).2 x.2, fun j a b hab => Subtype.ext (EquivLike.injective φ
      (congrArg Subtype.val hab)), fun i j => Set.ext fun y => ⟨?_, fun hy => ?_⟩,
    fun j x => hφtr _, fun j x y hxy => congrArg φ hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hmem _ _ _).2 hx
  · obtain ⟨x, hx, hxy⟩ := (hφ i j).symm.subset hy
    by_cases hij : i ≤ j
    · exact ⟨⟨x, L.alg_mono _ _ _ _ (Nat.zero_le i) le_rfl hx⟩, hx, Subtype.ext hxy⟩
    · have hx' : x ∈ L.alg 0 j := by
        rw [L.alg_eq_bot i j (le_of_not_ge hij)] at hx
        obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hx
        exact algebraMap_mem _ c
      exact ⟨⟨x, hx'⟩, hx, Subtype.ext hxy⟩

/-- The identification of regions given by maps of the lattices into the unions. -/
theorem exists_regionEquiv_of_maps {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q]
    [IIOneFactor Q] {P : Subfactor Q} {T' : P.JonesTower} {L' : StandardLambdaLattice}
    (G : ∀ j, L.alg 0 j →⋆ₐ[ℂ] T.Union) (hinj : ∀ j, Function.Injective (G j))
    (himg : ∀ i j, i ≤ j → G j '' {x | (x : L.Alg) ∈ L.alg i j} = T.commutantRegion i j)
    (htr : ∀ j (x : L.alg 0 j), T.unionTr (G j x) = L.tr x)
    (hG : ∀ j (x : L.alg 0 j) (y : L.alg 0 (j + 1)), (x : L.Alg) = y → G (j + 1) y = G j x)
    (G' : ∀ j, L'.alg 0 j →⋆ₐ[ℂ] T'.Union) (hinj' : ∀ j, Function.Injective (G' j))
    (himg' : ∀ i j, i ≤ j → G' j '' {x | (x : L'.Alg) ∈ L'.alg i j} = T'.commutantRegion i j)
    (htr' : ∀ j (x : L'.alg 0 j), T'.unionTr (G' j x) = L'.tr x)
    (hG' : ∀ j (x : L'.alg 0 j) (y : L'.alg 0 (j + 1)), (x : L'.Alg) = y → G' (j + 1) y = G' j x)
    (Φ : ∀ j, L.alg 0 j →⋆ₐ[ℂ] L'.alg 0 j) (hΦi : ∀ j, Function.Injective (Φ j))
    (hΦs : ∀ i j, Φ j '' {x : L.alg 0 j | (x : L.Alg) ∈ L.alg i j} =
      {y : L'.alg 0 j | (y : L'.Alg) ∈ L'.alg i j})
    (hΦtr : ∀ j x, L'.tr (Φ j x : L'.Alg) = L.tr x)
    (hΦ : ∀ j (x : L.alg 0 j) (y : L.alg 0 (j + 1)), (x : L.Alg) = y →
      (Φ j x : L'.Alg) = Φ (j + 1) y) :
    ∃ ψ : ∀ n, T.commutantRegion 1 (n + 1) ≃⋆ₐ[ℂ] T'.commutantRegion 1 (n + 1),
      (∀ n x, T'.unionTr (ψ n x : T'.Union) = T.unionTr (x : T.Union)) ∧
      (∀ n (x : T.commutantRegion 1 (n + 1)) (y : T.commutantRegion 1 (n + 1 + 1)),
        (x : T.Union) = y → (ψ (n + 1) y : T'.Union) = ψ n x) ∧
      ∀ n, 1 ≤ n → ∀ x : T.commutantRegion 1 (n + 1),
        (ψ n x : T'.Union) ∈ T'.commutantRegion 2 (n + 1) ↔
          (x : T.Union) ∈ T.commutantRegion 2 (n + 1) := by
  choose ψ hψ using fun n => exists_starAlgEquiv_of_image (G (n + 1)) (hinj _) (G' (n + 1))
    (hinj' _) (Φ (n + 1)) (hΦi _) (hΦs 1 (n + 1)) (himg 1 (n + 1) (Nat.le_add_left 1 n)) (himg' 1
        (n + 1) (Nat.le_add_left 1 n))
  have hrep : ∀ n (x : T.commutantRegion 1 (n + 1)), ∃ a, G (n + 1) a = (x : T.Union) :=
    fun n x => ((himg 1 (n + 1) (Nat.le_add_left 1 n)).symm.subset x.2).imp fun _ h => h.2
  refine ⟨ψ, fun n x => ?_, fun n x y hxy => ?_, fun n hn x => ?_⟩ <;> obtain ⟨a, ha⟩ := hrep n x
  · rw [hψ n x a ha, htr', ← ha, htr]
    exact hΦtr _ _
  · have hy := (hG (n + 1) a ⟨a, L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) a.2⟩ rfl).trans
      (ha.trans hxy)
    rw [hψ (n + 1) y _ hy, hψ n x a ha]
    exact hG' (n + 1) (Φ (n + 1) a) _ (hΦ (n + 1) a _ rfl)
  · rw [hψ n x a ha, ← SetLike.mem_coe, ← himg' 2 (n + 1) (by omega), ← hΦs 2 (n + 1),
      (hinj' _).mem_set_image, (hΦi _).mem_set_image, ← ha,
      ← SetLike.mem_coe (x := G (n + 1) a), ← himg 2 (n + 1) (by omega), (hinj _).mem_set_image]

/-- Towers with isomorphic standard invariants have isomorphic regions `P₁′ ∩ P_{n+1}`. -/
theorem exists_regionEquiv {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q]
    [IIOneFactor Q] {P : Subfactor Q} {T' : P.JonesTower} {L' : StandardLambdaLattice}
    (h : T.IsStandardInvariant L) (h' : T'.IsStandardInvariant L') (hiso : L.IsIsomorphic L') :
    ∃ ψ : ∀ n, T.commutantRegion 1 (n + 1) ≃⋆ₐ[ℂ] T'.commutantRegion 1 (n + 1),
      (∀ n x, T'.unionTr (ψ n x : T'.Union) = T.unionTr (x : T.Union)) ∧
      (∀ n (x : T.commutantRegion 1 (n + 1)) (y : T.commutantRegion 1 (n + 1 + 1)),
        (x : T.Union) = y → (ψ (n + 1) y : T'.Union) = ψ n x) ∧
      ∀ n, 1 ≤ n → ∀ x : T.commutantRegion 1 (n + 1),
        (ψ n x : T'.Union) ∈ T'.commutantRegion 2 (n + 1) ↔
          (x : T.Union) ∈ T.commutantRegion 2 (n + 1) :=
  h.exists_unionMap.elim fun G hG => h'.exists_unionMap.elim fun G' hG' =>
    (exists_levelMap hiso).elim fun Φ hΦ =>
      exists_regionEquiv_of_maps G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 G' hG'.1 hG'.2.1 hG'.2.2.1
        hG'.2.2.2 Φ hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2

end Canon.Subfactor.JonesTower

end
