import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries
import Canon.Lemmas.FurtherProofs.BlobGluing.SignedSets
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Topology.UnitInterval

/-!
# Tests for the chain complex of signed tuples

* The chains of degree `m` are the direct sum over the sets with `m` elements.
* The boundary of one and of two elements.
* If an element can be added to every set, then the complex is exact; this is the case for the
  configurations of intervals in an interval.  The complex of the boundary of a triangle has a
  homology class.
-/

noncomputable section

namespace PLBlob.SignedTuplesSanity

open CategoryTheory DirectSum Opposite SignedTuples FurtherProofs.BlobGluing
open FurtherProofs.BlobAction (entries_reorder)

variable {k β : Type} [CommRing k]

/-! ### Values -/

section Values

variable (V : (Finset β)ᵒᵖ ⥤ ModuleCat.{0} k)

/-- The sign of a tuple, relative to an order of the elements of `β`. -/
theorem exists_sign (β : Type) (m : ℕ) : ∃ s : (Fin m ↪ β) → ℤˣ, ∀ (B : Fin m ↪ β) σ,
    s (reorder B σ) = Equiv.Perm.sign σ * s B := by
  let := IsWellOrder.linearOrder (WellOrderingRel (α := β))
  choose s hs using exists_addTuple_single (R := ℤ) (L := ℤ) (γ := β) (m := m)
  refine ⟨s, fun B σ => Units.ext ?_⟩
  have h := addTuple_perm (R := ℤ) B σ (Finsupp.single ∅ (1 : ℤ))
  rw [hs B] at h
  have e : Finset.univ.map (reorder B σ) = Finset.univ.map B := entries_reorder B σ
  have h' := (hs (reorder B σ) 1).symm.trans h
  rw [e] at h'
  simpa using congr($h' (Finset.univ.map B))

theorem ofSets_injective (m : ℕ) : Function.Injective (ofSets V m) := by
  classical
  obtain ⟨s, hs⟩ := exists_sign β m
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  ext S
  let c : Chains V m →ₗ[k] V.obj (op S.1) :=
    lift (fun B => if h : entries B = S.1 then (s B : ℤ) • res V h.ge else 0) fun B σ x => by
      simp only [entries_reorder]
      split_ifs with h
      · simp [hs, res_res, mul_smul]
      · simp
  have hc : c ∘ₗ ofSets V m = (s (listing S) : ℤ) • DirectSum.component k _ _ S := by
    refine DirectSum.linearMap_ext k fun T => LinearMap.ext fun x => ?_
    simp only [c, LinearMap.comp_apply, ofSets, DirectSum.toModule_lof, lift_gen,
      LinearMap.smul_apply, DirectSum.component.of]
    split_ifs with h1 h2 h2
    · subst h2
      simp [res_res, res_refl]
    · exact absurd (Subtype.ext ((entries_listing T).symm.trans h1)) h2
    · exact absurd (h2 ▸ entries_listing T) h1
    · simp
  have h := congr($hc y)
  rw [LinearMap.comp_apply, hy, map_zero] at h
  rw [← one_smul ℤ (y S), ← Int.units_coe_mul_self (s (listing S)), mul_smul]
  exact (congrArg _ h.symm).trans (smul_zero _)

/-- **The chains of degree `m`** are the direct sum over the sets with `m` elements. -/
theorem nonempty_equiv (m : ℕ) :
    Nonempty ((complex V).X m ≃ₗ[k] ⨁ S : {S : Finset β // S.card = m}, V.obj (op S.1)) :=
  ⟨(LinearEquiv.ofBijective (ofSets V m) ⟨ofSets_injective V m, ofSets_surjective m⟩).symm⟩

/-- **Reversing the order** of two elements changes the sign. -/
theorem gen_swap (B : Fin 2 ↪ β) (x : V.obj (op (entries B))) :
    gen V (reorder B (Equiv.swap 0 1)) (entries_subset _ B) x = -gen V B subset_rfl x :=
  (gen_reorder V B (Equiv.swap 0 1) subset_rfl x).trans (by simp)

/-- The tuple `(b)`. -/
abbrev one (b : β) : Fin 1 ↪ β := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩

theorem one_subset {m : ℕ} (B : Fin m ↪ β) (i : Fin m) : entries (one (B i)) ⊆ entries B :=
  fun b hb => by
    obtain ⟨-, -, rfl⟩ := Finset.mem_map.1 hb
    exact Finset.mem_map_of_mem B (Finset.mem_univ i)

/-- The boundary of `(b)` is the empty tuple. -/
theorem toEmpty_d_one (b : β) (x : V.obj (op (entries (one b)))) :
    toEmpty V ((complex V).d 1 0 (gen V (one b) subset_rfl x)) =
      res V (Finset.empty_subset _) x := by
  rw [complex_d]
  refine (congrArg (toEmpty V) (boundary_gen V (one b) _ x)).trans ?_
  simp [toEmpty, lift_gen, res_res]

theorem boundary_two (B : Fin 2 ↪ β) (x : V.obj (op (entries B))) :
    boundary V 1 (gen V B subset_rfl x) =
      gen V (one (B 1)) (one_subset B 1) x - gen V (one (B 0)) (one_subset B 0) x := by
  refine (boundary_gen V B _ x).trans ?_
  have h (i : Fin 2) (j) (h : i.succAbove 0 = j) : forget B i = one (B j) :=
    DFunLike.ext _ _ fun l => by rw [Subsingleton.elim l 0]; exact congrArg B h
  rw [Fin.sum_univ_two, gen_congr V (h 0 1 rfl) _ (one_subset B 1),
    gen_congr V (h 1 0 rfl) _ (one_subset B 0)]
  simp [sub_eq_add_neg]

/-- The boundary of `(b, c)` is `(c) - (b)`. -/
theorem d_two (B : Fin 2 ↪ β) (x : V.obj (op (entries B))) :
    (complex V).d 2 1 (gen V B subset_rfl x) =
      gen V (one (B 1)) (one_subset B 1) x - gen V (one (B 0)) (one_subset B 0) x := by
  rw [complex_d]
  exact boundary_two V B x

theorem exactAt_succ_iff (m : ℕ) : (complex V).ExactAt (m + 1) ↔
    ∀ z, boundary V m z = 0 → ∃ y, boundary V (m + 1) y = z := by
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (ChainComplex.prev _ _)
    (ChainComplex.next_nat_succ m), ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, complex_d]
  rfl

theorem exactAt_zero_iff : (complex V).ExactAt 0 ↔ Function.Surjective (boundary V 0) := by
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (ChainComplex.prev _ _) ChainComplex.next_nat_zero,
    ShortComplex.moduleCat_exact_iff]
  have h0 : (complex V).d 0 0 = 0 := (complex V).shape 0 0 (by simp)
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, complex_d]
  exact ⟨fun h z => h z congr($h0 z), fun h z _ => h z⟩

end Values

/-! ### Coefficients in a simplicial complex -/

section Faces

/-- The coefficients on the set `S`. -/
abbrev coefficients (k : Type) [CommRing k] (F : LowerSet (Finset β)) (S : Finset β) :
    Submodule k k :=
  ⨆ _ : S ∈ F, ⊤

variable (k) in
/-- The coefficients `k` on the sets of a family that is closed under subsets, and `0` on the other
sets. -/
def faces (F : LowerSet (Finset β)) : (Finset β)ᵒᵖ ⥤ ModuleCat.{0} k where
  obj S := .of k (coefficients k F S.unop)
  map f := ModuleCat.ofHom <| Submodule.inclusion <|
    iSup_mono' fun h => ⟨F.lower (leOfHom f.unop) h, le_rfl⟩

variable (k) in
/-- The coefficient `1` on a set of the family. -/
def unit {F : LowerSet (Finset β)} {S : Finset β} (h : S ∈ F) : (faces k F).obj (op S) :=
  (⟨1, Submodule.mem_iSup_of_mem h trivial⟩ : coefficients k F S)

theorem coefficients_eq_bot {F : LowerSet (Finset β)} {S : Finset β} (h : S ∉ F) :
    coefficients k F S = ⊥ := by
  simp [h]

variable (k) in
/-- **If an element can be added to every set, then the complex is acyclic.** -/
theorem acyclic_faces {F : LowerSet (Finset β)} (b : β) (h : ∀ S ∈ F, ∃ T ∈ F, S ⊆ T ∧ b ∈ T) :
    (complex (faces k F)).Acyclic := fun m => by
  let := IsWellOrder.linearOrder (WellOrderingRel (α := β))
  let ι (S : Finset β) : (faces k F).obj (op S) →ₗ[k] k := (coefficients k F S).subtype
  have hι {S T : Finset β} (h : T ⊆ S) (x : (faces k F).obj (op S)) :
      ι T (res (faces k F) h x) = ι S x := rfl
  have hr (m : ℕ) : LinearMap.range (toSets (.refl β) hι m) =
      chainsOn {S | S.card = m} (coefficients k F) := by
    rw [range_toSets]
    congr 1
    ext S : 1
    rw [show S.map (Equiv.refl β).symm.toEmbedding = S from Finset.map_refl]
    exact Submodule.range_subtype _
  have hinj := toSets_injective (.refl β) hι fun S => Subtype.val_injective
  have hadd (m : ℕ) (z : Chains (faces k F) m) : ∃ y, toSets (.refl β) hι (m + 1) y =
      addPoint k k b (toSets (.refl β) hι m z) := by
    rw [← LinearMap.mem_range, hr]
    refine addPoint_mem_chainsOn (fun S hS hb hV => ?_) ((hr m).le ⟨z, rfl⟩)
    obtain ⟨T, hT, hST, hbT⟩ := h S (not_not.1 (hV.imp coefficients_eq_bot))
    refine ⟨(Finset.card_insert_of_notMem hb).trans (congrArg (· + 1) hS), ?_⟩
    exact iSup_mono' fun _ => ⟨F.lower (Finset.insert_subset hbT hST) hT, le_rfl⟩
  have hd (m : ℕ) (z : Chains (faces k F) m) (hz : setDiff k k (toSets (.refl β) hι m z) = 0) :
      ∃ y, boundary (faces k F) m y = z := by
    obtain ⟨y, hy⟩ := hadd m z
    refine ⟨y, hinj m ?_⟩
    rw [← setDiff_toSets, hy, setDiff_addPoint, hz, map_zero, sub_zero]
  have h0 : setDiff k k ∘ₗ toSets (.refl β) hι 0 = 0 := hom_ext fun B x => by
    simp [toSets_gen, addTuple, setDiff_single]
  cases m with
  | zero => exact (exactAt_zero_iff _).2 fun z => hd 0 z congr($h0 z)
  | succ m =>
    refine (exactAt_succ_iff _ m).2 fun z hz => hd (m + 1) z ?_
    rw [setDiff_toSets, hz, map_zero]

/-- The closed intervals in the unit interval. -/
abbrev Interval : Type := {p : unitInterval × unitInterval // p.1 < p.2}

/-- The configurations of intervals: any two are nested or have disjoint interiors. -/
def configurations : LowerSet (Finset Interval) where
  carrier := {S | (S : Set Interval).Pairwise fun p q =>
    Set.Icc p.1.1 p.1.2 ⊆ Set.Icc q.1.1 q.1.2 ∨ Set.Icc q.1.1 q.1.2 ⊆ Set.Icc p.1.1 p.1.2 ∨
      Disjoint (Set.Ioo p.1.1 p.1.2) (Set.Ioo q.1.1 q.1.2)}
  lower' _ _ h hS := Set.Pairwise.mono (Finset.coe_subset.2 h) hS

/-- The whole interval can be added to every configuration of intervals. -/
theorem acyclic_configurations : (complex (faces k configurations)).Acyclic :=
  acyclic_faces k ⟨(0, 1), zero_lt_one⟩ fun S hS => by
    classical
    refine ⟨insert _ S, ?_, Finset.subset_insert _ S, Finset.mem_insert_self _ _⟩
    change ((insert _ S : Finset Interval) : Set Interval).Pairwise _
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hS, fun p _ _ => ?_⟩
    have h : Set.Icc p.1.1 p.1.2 ⊆ Set.Icc 0 1 := fun x _ => ⟨x.2.1, x.2.2⟩
    exact ⟨.inr (.inl h), .inl h⟩

/-- The boundary of a triangle. -/
def triangle : LowerSet (Finset (Fin 3)) :=
  ⟨{S | S.card ≤ 2}, fun _ _ h hS => (Finset.card_le_card h).trans hS⟩

/-- **The boundary of a triangle** has a homology class. -/
theorem not_exactAt_triangle : ¬(complex (faces ℚ triangle)).ExactAt 2 := fun h => by
  have h1 (b : Fin 3) : entries (one b) ∈ triangle := by
    change (Finset.card _ ≤ 2); simp
  have h2 (B : Fin 2 ↪ Fin 3) : entries B ∈ triangle := by
    change (Finset.card _ ≤ 2); simp
  let e (B : Fin 2 ↪ Fin 3) : Chains (faces ℚ triangle) 2 := gen _ B subset_rfl (unit ℚ (h2 B))
  let v (b : Fin 3) : Chains (faces ℚ triangle) 1 := gen _ (one b) subset_rfl (unit ℚ (h1 b))
  have he (B : Fin 2 ↪ Fin 3) : boundary _ 1 (e B) = v (B 1) - v (B 0) := by
    refine (boundary_two _ B _).trans ?_
    rw [← gen_res _ _ subset_rfl (one_subset B 1), ← gen_res _ _ subset_rfl (one_subset B 0)]
    rfl
  let r (i : Fin 3) : Fin 2 ↪ Fin 3 := ⟨![i, i + 1], by decide +revert⟩
  have hz : boundary _ 1 (∑ i, e (r i)) = 0 := by
    simp only [map_sum, he, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) v)
  obtain ⟨y, hy⟩ := (exactAt_succ_iff _ 1).1 h _ hz
  have hy0 : boundary (faces ℚ triangle) 2 = 0 := hom_ext fun B x => by
    have hB : entries B ∉ triangle := fun h => by
      have : (entries B).card ≤ 2 := h
      simp at this
    have hx : x = 0 := Subtype.ext ((Submodule.mem_bot ℚ).1 ((coefficients_eq_bot hB).le x.2))
    rw [hx, map_zero, map_zero, map_zero]
  let s : Fin 3 → ℚ := ![0, 1, -1]
  have hs (i : Fin 3) : s (-i) = -s i := by fin_cases i <;> simp [s]
  let f : Chains (faces ℚ triangle) 2 →ₗ[ℚ] ℚ :=
    lift (fun B => s (B 1 - B 0) • (coefficients ℚ triangle (entries B)).subtype) fun B σ x => by
      have hσ : s (B (σ 1) - B (σ 0)) = (Equiv.Perm.sign σ : ℤ) * s (B 1 - B 0) := by
        obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by decide +revert
        · simp
        · simp [← hs]
      change s (B (σ 1) - B (σ 0)) * x.1 = (Equiv.Perm.sign σ : ℤ) • (s (B 1 - B 0) * x.1)
      rw [hσ, mul_assoc, zsmul_eq_mul]
  have hf (B) : f (e B) = s (B 1 - B 0) := (lift_gen ..).trans (mul_one _)
  have := congrArg f hy
  rw [hy0, map_sum] at this
  simp [hf, r, s] at this

end Faces

end PLBlob.SignedTuplesSanity

end
