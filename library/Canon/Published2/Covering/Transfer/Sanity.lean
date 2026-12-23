import Canon.Lemmas.Links2.Covering.ChainTransfer
import Canon.Published2.Covering.Transfer
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for the transfer of a finite-sheeted covering

* Followed by the map induced by the covering, the transfer of an `N`-sheeted covering is
  multiplication by `N`, on chains and on homology.
* For a double cover with covering transformation `d`, the transfer after the map induced by the
  covering is `1 + d`.
* The image of the transfer is fixed by all covering transformations.
* For the double cover of the circle by itself, the loop that runs once around the circle goes to
  the sum of two half turns.
* The transfer with coefficients in an object is given by the transfer on integral chains.
-/

namespace Published2.CoveringTransferTests

open CategoryTheory Limits Simplicial AlgebraicTopology Covering

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (A : C)
  {E X : TopCat.{w}} {p : E ⟶ X} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)

/-- If `s` is the set of all lifts of the simplex `σ`, then the transfer sends `σ` to the sum of the
simplices in `s`. -/
theorem ι_transferChain {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (s : Finset ((TopCat.toSSet.obj E) _⦋n⦌))
    (hs : ∀ τ, τ ∈ s ↔ (TopCat.toSSet.map p).app _ τ = σ) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (transferChain A hp hfin).f n =
      ∑ τ ∈ s, (TopCat.toSSet.obj E).ιChainComplex τ := by
  refine (Sigma.ι_desc _ _).trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext τ
  rw [Set.Finite.mem_toFinset, hs]
  rfl

/-- For an `N`-sheeted covering, the transfer followed by the chain map induced by the covering is
multiplication by `N`. -/
theorem transferChain_comp_map {N : ℕ} (hN : ∀ x, (p ⁻¹' {x}).ncard = N) :
    transferChain A hp hfin ≫ SSet.chainComplexMap (TopCat.toSSet.map p) A = N • 𝟙 _ := by
  ext n σ
  have hs := finite_simplex_lifts hp hfin σ
  have hcard : hs.toFinset.card = N := by
    rw [← Set.ncard_eq_toFinset_card _ hs, ← hN (X.toSSetObjEquiv _ σ (stdSimplex.vertex 0)),
      ← (bijOn_simplex_lifts hp σ (stdSimplex.vertex 0)).image_eq,
      (bijOn_simplex_lifts hp σ (stdSimplex.vertex 0)).injOn.ncard_image]
  have h₁ := ι_transferChain A hp hfin σ hs.toFinset fun τ => hs.mem_toFinset
  rw [HomologicalComplex.comp_f, ← Category.assoc, h₁, Preadditive.sum_comp,
    Finset.sum_congr rfl fun τ hτ => (SSet.ι_chainComplexMap_f _ _ _ _ τ).trans
      (congrArg _ (hs.mem_toFinset.1 hτ)), Finset.sum_const, hcard]
  simp

/-- For an `N`-sheeted covering, the transfer on homology followed by the map induced by the
covering is multiplication by `N`. -/
theorem transfer_comp_map [CategoryWithHomology C] {N : ℕ} (hN : ∀ x, (p ⁻¹' {x}).ncard = N)
    (n : ℕ) :
    transfer A n hp hfin ≫ ((singularHomologyFunctor C n).obj A).map p = N • 𝟙 _ := by
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
  refine (congrArg (HomologicalComplex.homologyMap · n)
    (transferChain_comp_map A hp hfin hN)).trans ?_
  exact ((HomologicalComplex.homologyFunctor C _ n).map_nsmul).trans
    (congrArg _ (HomologicalComplex.homologyMap_id _ _))

/-- A map over the base sends a lift of a simplex to a lift of the same simplex. -/
theorem map_deck {d : E ⟶ E} (hd : d ≫ p = p) {n : SimplexCategoryᵒᵖ}
    (τ : (TopCat.toSSet.obj E).obj n) :
    (TopCat.toSSet.map p).app n ((TopCat.toSSet.map d).app n τ) =
      (TopCat.toSSet.map p).app n τ := by
  conv_rhs => rw [← hd]
  rfl

/-- The transfer of a chain is fixed by every covering transformation. -/
theorem transferChain_comp_deck (d : E ≅ E) (hd : d.hom ≫ p = p) :
    transferChain A hp hfin ≫ SSet.chainComplexMap (TopCat.toSSet.map d.hom) A =
      transferChain A hp hfin := by
  ext n σ
  have hs := finite_simplex_lifts hp hfin σ
  have h₁ := ι_transferChain A hp hfin σ hs.toFinset fun τ => hs.mem_toFinset
  rw [HomologicalComplex.comp_f, ← Category.assoc, h₁, Preadditive.sum_comp]
  refine (Finset.sum_congr rfl fun τ _ => SSet.ι_chainComplexMap_f _ _ _ _ τ).trans ?_
  have hd' : d.inv ≫ p = p := by rw [Iso.inv_comp_eq, hd]
  refine Finset.sum_nbij' ((TopCat.toSSet.map d.hom).app _) ((TopCat.toSSet.map d.inv).app _)
    (fun τ hτ => ?_) (fun τ hτ => ?_) (fun τ _ => ?_) (fun τ _ => ?_) fun _ _ => rfl
  · exact hs.mem_toFinset.2 ((map_deck hd τ).trans (hs.mem_toFinset.1 hτ))
  · exact hs.mem_toFinset.2 ((map_deck hd' τ).trans (hs.mem_toFinset.1 hτ))
  · have h := congrArg (fun f => (TopCat.toSSet.map f).app _ τ) d.hom_inv_id
    exact h
  · have h := congrArg (fun f => (TopCat.toSSet.map f).app _ τ) d.inv_hom_id
    exact h

open Classical in
/-- For a double cover with the covering transformation `d`, the transfer of the image of a chain
`c` of the total space is `c + d c`. -/
theorem map_comp_transferChain (d : E ⟶ E) (hd : d ≫ p = p) (hfree : ∀ e, d e ≠ e)
    (htwo : ∀ e e', p e = p e' → e' = e ∨ e' = d e) :
    SSet.chainComplexMap (TopCat.toSSet.map p) A ≫ transferChain A hp hfin =
      𝟙 _ + SSet.chainComplexMap (TopCat.toSSet.map d) A := by
  ext n τ
  have hne : τ ≠ (TopCat.toSSet.map d).app _ τ := fun h => hfree
    (E.toSSetObjEquiv _ τ (stdSimplex.vertex 0))
    (congrArg (fun τ => E.toSSetObjEquiv _ τ (stdSimplex.vertex 0)) h).symm
  rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f,
    ι_transferChain A hp hfin _ {τ, (TopCat.toSSet.map d).app _ τ}, Finset.sum_pair hne,
    HomologicalComplex.add_f_apply, Preadditive.comp_add, SSet.ι_chainComplexMap_f]
  · simp
  · intro τ'
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h => ?_⟩
    · rintro (rfl | rfl)
      exacts [rfl, map_deck hd τ]
    · have hb := bijOn_simplex_lifts hp ((TopCat.toSSet.map p).app _ τ) (stdSimplex.vertex 0)
      refine (htwo _ _ (hb.mapsTo h).symm).imp (fun h' => ?_) fun h' => ?_
      · exact hb.injOn h rfl h'
      · exact hb.injOn h (map_deck hd τ) h'

/-- The transfer of the one-sheeted covering of a space by itself is the identity, here on integral
chains. -/
theorem transferChain_id (X : TopCat.{0}) (hp : IsCoveringMap (𝟙 X))
    (hfin : ∀ x, (𝟙 X ⁻¹' {x}).Finite) :
    transferChain (ModuleCat.of ℤ ℤ) hp hfin = 𝟙 _ := by
  have h := transferChain_comp_map (ModuleCat.of ℤ ℤ) hp hfin (N := 1) fun x => by
    rw [Set.ncard_eq_one]
    exact ⟨x, rfl⟩
  rwa [one_smul, CategoryTheory.Functor.map_id, SSet.chainComplexMap,
    CategoryTheory.Functor.map_id, Category.comp_id] at h

/-- The transfer of the one-sheeted covering of a space by itself is the identity of its integral
homology. -/
theorem transfer_id (X : TopCat.{0}) (hp : IsCoveringMap (𝟙 X)) (hfin : ∀ x, (𝟙 X ⁻¹' {x}).Finite)
    (n : ℕ) : transfer (ModuleCat.of ℤ ℤ) n hp hfin = 𝟙 _ :=
  (congrArg (HomologicalComplex.homologyMap · n) (transferChain_id X hp hfin)).trans
    (HomologicalComplex.homologyMap_id _ _)

/-- The double cover of the circle `ℝ / ℤ` by itself: multiplication by two. -/
def double : TopCat.of UnitAddCircle ⟶ TopCat.of UnitAddCircle :=
  TopCat.ofHom ⟨fun x => 2 • x, by fun_prop⟩

theorem isCoveringMap_double : IsCoveringMap double :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap

/-- Two points of the circle with the same image under the double cover are equal or opposite. -/
theorem double_eq_double_iff {x y : UnitAddCircle} :
    2 • x = 2 • y ↔ x = y ∨ x = y + ((1 / 2 : ℝ) : UnitAddCircle) := by
  have h (z : UnitAddCircle) : 2 • z = 0 ↔ z = 0 ∨ z = ((1 / 2 : ℝ) : UnitAddCircle) := by
    constructor
    · induction z using QuotientAddGroup.induction_on with
      | H r =>
        intro hr
        rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hr
        obtain ⟨n, hn⟩ := hr
        obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
        · left
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨k, by push_cast [zsmul_eq_mul, nsmul_eq_mul] at hn ⊢; linarith⟩
        · right
          rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
          exact ⟨k, by push_cast [zsmul_eq_mul, nsmul_eq_mul] at hn ⊢; linarith⟩
    · rintro (rfl | rfl)
      · simp
      · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
        exact ⟨1, by norm_num⟩
  rw [← sub_eq_zero, ← smul_sub, h, sub_eq_zero, sub_eq_iff_eq_add']

/-- The fibres of the double cover of the circle are finite. -/
theorem finite_fibre_double (x : UnitAddCircle) : (double ⁻¹' {x}).Finite := by
  obtain h | ⟨y, hy⟩ := (double ⁻¹' {x}).eq_empty_or_nonempty
  · rw [h]
    exact Set.finite_empty
  · refine Set.Finite.subset (Set.toFinite {y, y + ((1 / 2 : ℝ) : UnitAddCircle)}) fun z hz => ?_
    exact double_eq_double_iff.1 ((hz : 2 • z = x).trans (hy : 2 • y = x).symm)

/-- The singular `1`-simplex of the circle that starts at the point `a` and runs through an arc of
length `b`. -/
def arc (a b : ℝ) : (TopCat.toSSet.obj (TopCat.of UnitAddCircle)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun t => ((a + b * t.1 1 : ℝ) : UnitAddCircle), (AddCircle.continuous_mk' 1).comp
      (continuous_const.add (continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val)))⟩

open Classical in
/-- The loop that runs once around the circle has two lifts to the double cover, the two half
turns, and its transfer is their sum. -/
theorem transfer_loop {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Preadditive C] (A : C) :
    (TopCat.toSSet.obj (TopCat.of UnitAddCircle)).ιChainComplex (R := A) (arc 0 1) ≫
        (transferChain A isCoveringMap_double finite_fibre_double).f 1 =
      (TopCat.toSSet.obj (TopCat.of UnitAddCircle)).ιChainComplex (arc 0 (1 / 2)) +
        (TopCat.toSSet.obj (TopCat.of UnitAddCircle)).ιChainComplex (arc (1 / 2) (1 / 2)) := by
  have harc (a : ℝ) (ha : 2 * a = 0 ∨ 2 * a = 1) :
      (TopCat.toSSet.map double).app _ (arc a (1 / 2)) = arc 0 1 := by
    refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t => ?_)
    change 2 • ((a + 1 / 2 * t.1 1 : ℝ) : UnitAddCircle) = ((0 + 1 * t.1 1 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    obtain h | h := ha
    · exact ⟨0, by simp only [nsmul_eq_mul, zsmul_eq_mul]; push_cast; linarith⟩
    · exact ⟨1, by simp only [nsmul_eq_mul, zsmul_eq_mul]; push_cast; linarith⟩
  have hval (a : ℝ) : TopCat.toSSetObjEquiv _ _ (arc a (1 / 2)) (stdSimplex.vertex 0) =
      ((a : ℝ) : UnitAddCircle) := by
    change ((a + 1 / 2 * (stdSimplex.vertex (0 : Fin 2)).1 1 : ℝ) : UnitAddCircle) = _
    simp
  have hne : arc 0 (1 / 2) ≠ arc (1 / 2) (1 / 2) := fun h => by
    have h' := congrArg (fun τ => TopCat.toSSetObjEquiv _ _ τ (stdSimplex.vertex 0)) h
    rw [hval, hval, eq_comm, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at h'
    obtain ⟨n, hn⟩ := h'
    rw [zsmul_eq_mul, mul_one] at hn
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  rw [ι_transferChain A _ _ _ {arc 0 (1 / 2), arc (1 / 2) (1 / 2)}, Finset.sum_pair hne]
  intro τ
  rw [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h => ?_⟩
  · rintro (rfl | rfl)
    exacts [harc 0 (by norm_num), harc (1 / 2) (by norm_num)]
  · have hb := bijOn_simplex_lifts isCoveringMap_double (arc 0 1) (stdSimplex.vertex 0)
    have h₀ := hb.mapsTo (harc 0 (by norm_num))
    have hτ := (hb.mapsTo h).trans h₀.symm
    refine (double_eq_double_iff.1 hτ).imp (fun h' => ?_) fun h' => ?_
    · exact hb.injOn h (harc 0 (by norm_num)) h'
    · refine hb.injOn h (harc (1 / 2) (by norm_num)) (h'.trans ?_)
      rw [hval, hval, AddCircle.coe_zero, zero_add]

end

/-- The transfer on chains with coefficients is given by the transfer on integral chains. -/
theorem linearCombination_chainTransfer {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] {E X : Type w} [TopologicalSpace E] [TopologicalSpace X] (A : C) {p : C(E, X)}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (n : ℕ) (c : singularChain X n) :
    Finsupp.linearCombination ℤ (fun τ => (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex τ)
        (Published3.chainTransfer p n c) =
      Finsupp.linearCombination ℤ
        (fun σ => (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := A) σ) c ≫
          (transferChain A (p := TopCat.ofHom p) hp hfin).f n :=
  linearCombination_ι_chainTransfer A hp hfin n c

end Published2.CoveringTransferTests
