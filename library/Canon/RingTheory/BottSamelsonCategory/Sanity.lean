import Canon.RingTheory.BottSamelsonCategory
import Canon.Lemmas.RepresentationTheory.Soergel.RankOne

/-!
# Tests for the category of Bott–Samelson bimodules

* Objects: `B_∅` is `R` (`slot_bijective_empty`); `B_s` is the bimodule `R ⊗ R (1)` of
  `BottSamelsonBimodule.gradedBimod` (`factor_mem_piece`, `exists_factor_preimage`); the element
  `1 ⊗ ⋯ ⊗ 1` of `n` letters has degree `-n` (`one_mem_piece`, `one_mem_piece_iff`); the two
  actions differ (`smul_one_ne_op_smul_one`).
* Morphisms: they commute with both actions (`toMap_smul`, `toMap_op_smul`); each is in exactly
  one way a finite sum of homogeneous ones (`exists_sum_eq`, `BottSamelsonBimodule.WordCat.coe_homDegree_injective`); the
  endomorphisms of `B_∅` are the multiplications by elements of `R` (`end_empty`,
  `exists_mulBy`); not every additive map is one (`not_exists_toMap_eq`); the multiplication
  `B_s → R` is one of degree `1` (`exists_mu`) and the degree-zero maps `B_s → R` vanish on `1`
  (`homDegree_zero_apply_one`); scalars act (`toMap_smul_scalar`).
* Tensor product: `B_(w ++ v)` is spanned by the `a ⊗ b` and `R` passes across the sign
  (`ext_tmul'`, `tmul_balanced`); degrees add (`tmul_mem`); maps act factorwise
  (`toMap_tensorHom_tmul`); the unit and the concatenation (`tensor_word`, `unit_word`).
* The source's setting: for every realization the linear forms have degree `2` and the root
  `-1 + 2` in `B_s` (`root_mem_piece`), each `B_w` is graded (`isInternal`); for `A₁` over `ℚ`
  the morphisms of each degree are those maps (`mem_degree`, `isInternal_degree`,
  `rankOne_exists_degree_one`), there is none `B_s → R` below degree `1`
  (`degree_letter_unit_eq_zero`) and a tensor of morphisms acts on the factors
  (`obj_tensorHom_tmul`); invariants slide across the sign (`obj_invariant_slides`,
  `rankOne_exists_degree_one_from_unit`), `End B_∅` is `R` (`end_unit_degree`); `1 ⊗ 1` has degree `-1` (`rankOne_one_mem_piece`), there is a morphism of degree `1`
  (`rankOne_exists_mu`) and the two actions of the root on `B_s`
  differ (`rankOne_root_actions`), so `B_s` is not isomorphic to `R` (`rankOne_isEmpty_iso`);
  the category of a realization has the words as objects (`exists_eq_obj`, `hom_eq`,
  `obj_append`).
-/

namespace BottSamelsonBimodule

open CategoryTheory MonoidalCategory MulOpposite WordCat

namespace CategorySanity

section General

variable {R : Type*} [CommRing R] {ι : Type*} {s : ι → R →+* R} {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] {𝒜 : ℤ → σ} [GradedRing 𝒜]

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- The bimodule of the empty word is `R`. -/
theorem slot_bijective_empty :
    Function.Bijective (Expression.slot s (WordCat.mk [] : WordCat s 𝒜).word.get 0) :=
  SlotTensor.slotHom_bijective_of_isEmpty s _

/-- The element `1` of a word of `n` letters has degree `-n`. -/
theorem one_mem_piece (X : WordCat s 𝒜) : (1 : X.Carrier) ∈ X.piece (-(X.word.length : ℤ)) :=
  Expression.one_mem_piece s _ 𝒜

/-- The element `1` of a word of `n` letters has no other degree, when `R` is not zero. -/
theorem one_mem_piece_iff [Nontrivial R] (X : WordCat s 𝒜)
    (hs : ∀ i e, ∀ r ∈ 𝒜 e, s i r ∈ 𝒜 e) (d : ℤ) :
    (1 : X.Carrier) ∈ X.piece d ↔ d = -(X.word.length : ℤ) := by
  refine ⟨fun h => ?_, fun h => h ▸ one_mem_piece X⟩
  have h1 := Expression.expand_of_mem s X.word.get 𝒜 hs h
  rw [map_one, AddMonoidAlgebra.one_def] at h1
  have h2 : (AddMonoidAlgebra.single (0 : ℤ) (1 : X.Carrier)).coeff (d + X.word.length) = 1 := by
    rw [h1]; simp
  by_contra hd
  have h3 : (1 : R) = 0 := by
    have h4 := congrArg (SlotTensor.mulAll s X.word.get) h2
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)] at h4
    exact ((map_one (SlotTensor.mulAll s X.word.get)).symm.trans h4.symm).trans
      (map_zero (SlotTensor.mulAll s X.word.get))
  exact one_ne_zero h3

/-- `a ⊗ b` of degree `d` in `B_s = R ⊗ R (1)` has degree `d` in the bimodule of the one-letter
word. -/
theorem factor_mem_piece (i : ι) {d : ℤ} {b : BottSamelsonBimodule (s i)}
    (hb : b ∈ BottSamelsonBimodule.piece (s i) 𝒜 d) :
    Expression.factor s (WordCat.mk [i] : WordCat s 𝒜).word.get 0 b ∈ (WordCat.mk [i] : WordCat s 𝒜).piece d := by
  rw [BottSamelsonBimodule.piece] at hb
  induction hb using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨p, q, a, c, ha, hc, hpq, rfl⟩ := hb
    have e : a • op c • cId (s i) = (a ⊗ₜ[RingHom.eqLocus (s i) (RingHom.id R)] c :) := by
      show a • ((1 : R) ⊗ₜ[RingHom.eqLocus (s i) (RingHom.id R)] c *
        (1 : R) ⊗ₜ[RingHom.eqLocus (s i) (RingHom.id R)] (1 : R)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      simp
    rw [e]
    erw [SlotTensor.factorHom_tmul]
    exact Expression.mul_mem_piece s _ 𝒜 (i := p - 1) (j := q - 1) (by simp; omega)
      (Expression.slot_mem_piece s _ 𝒜 _ ha) (Expression.slot_mem_piece s _ 𝒜 _ hc)
  | zero => erw [map_zero]; exact AddSubgroup.zero_mem _
  | add p q _ _ hp hq => erw [map_add]; exact AddSubgroup.add_mem _ hp hq
  | neg p _ hp => erw [map_neg]; exact AddSubgroup.neg_mem _ hp

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- The bimodule of a one-letter word is `B_s`. -/
theorem exists_factor_preimage (i : ι) :
    Function.Bijective (Expression.factor s (WordCat.mk [i] : WordCat s 𝒜).word.get 0) :=
  SlotTensor.factorHom_bijective_of_one s _

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- In a word starting with a letter that moves `r` the two actions of `r` on `1` differ. -/
theorem smul_one_ne_op_smul_one (i : ι) {r : R} (hr : s i r ≠ r) :
    r • (1 : (WordCat.mk [i] : WordCat s 𝒜).Carrier) ≠ op r • (1 : (WordCat.mk [i] : WordCat s 𝒜).Carrier) := by
  intro h
  rw [Expression.smul_eq, Expression.op_smul_eq, mul_one, mul_one] at h
  have h1 := congrArg (SlotTensor.twistAt s (WordCat.mk [i] : WordCat s 𝒜).word.get 0) h
  refine hr ?_
  erw [SlotTensor.twistAt_slotHom_castSucc s (WordCat.mk [i] : WordCat s 𝒜).word.get 0 r,
    SlotTensor.twistAt_slotHom_succ s (WordCat.mk [i] : WordCat s 𝒜).word.get 0 r] at h1
  exact h1.symm

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- Morphisms commute with the left action. -/
theorem toMap_smul {X Y : WordCat s 𝒜} (f : X ⟶ Y) (r : R) (u : X.Carrier) :
    toMap f (r • u) = r • toMap f u :=
  map_smul (toMap_mem f) r u

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- Morphisms commute with the right action. -/
theorem toMap_op_smul {X Y : WordCat s 𝒜} (f : X ⟶ Y) (r : R) (u : X.Carrier) :
    toMap f (op r • u) = op r • toMap f u :=
  map_op_smul (toMap_mem f) r u

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- Every morphism is a finite sum of homogeneous ones. -/
theorem exists_sum_eq {X Y : WordCat s 𝒜} (f : X ⟶ Y) :
    ∃ z : DirectSum ℤ fun n => homDegree X Y n,
      DirectSum.coeAddMonoidHom (fun n => homDegree X Y n) z = toMap f :=
  homSubgroup_induction
    (p := fun g => ∃ z, DirectSum.coeAddMonoidHom (fun n => homDegree X Y n) z = g)
    (fun n g hg => ⟨DirectSum.of (fun n => homDegree X Y n) n ⟨g, hg⟩,
      DirectSum.coeAddMonoidHom_of _ _ _⟩)
    ⟨0, map_zero _⟩
    (fun g g' ⟨z, hz⟩ ⟨z', hz'⟩ => ⟨z + z', by rw [map_add, hz, hz']⟩) (toMap_mem f)

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- The endomorphisms of `B_∅ = R` are multiplications. -/
theorem end_empty (f : (WordCat.mk [] : WordCat s 𝒜) ⟶ (WordCat.mk [])) :
    ∃ r : R, ∀ u, toMap f u = r • u := by
  obtain ⟨r, hr⟩ := exists_slot_eq (toMap f 1)
  refine ⟨r, fun u => ?_⟩
  obtain ⟨t, rfl⟩ := exists_slot_eq u
  have h := toMap_smul f t 1
  rw [Expression.smul_eq, mul_one, ← hr] at h
  rw [h, Expression.smul_eq, Expression.smul_eq, mul_comm]

/-- Multiplication by an element of degree `n` has degree `n` on `B_∅ = R`. -/
theorem mulBy_mem_homDegree {n : ℤ} {a : R} (ha : a ∈ 𝒜 n) :
    DistribSMul.toAddMonoidHom (WordCat.mk [] : WordCat s 𝒜).Carrier a ∈
      homDegree (WordCat.mk [] : WordCat s 𝒜) (WordCat.mk []) n :=
  mem_homDegree.mpr ⟨fun (r : R) u => smul_comm a r u, fun (r : R) u => smul_comm a (op r) u,
    fun d u hu => Expression.mul_mem_piece s _ 𝒜 (i := n) (j := d) (by simp; omega)
      (by have h := Expression.slot_mem_piece s (WordCat.mk [] : WordCat s 𝒜).word.get 𝒜 0 ha
          simpa using h) hu⟩

/-- Multiplication by a homogeneous element is an endomorphism of `B_∅ = R`. -/
theorem exists_mulBy {n : ℤ} {a : R} (ha : a ∈ 𝒜 n) :
    ∃ f : (WordCat.mk [] : WordCat s 𝒜) ⟶ (WordCat.mk []), ∀ u, toMap f u = a • u :=
  ⟨ofMap _ (mem_homSubgroup (mulBy_mem_homDegree ha)), fun _ => rfl⟩

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An additive map that kills `1` and not some `a` is no morphism of `B_∅`. -/
theorem not_exists_toMap_eq (F : (WordCat.mk [] : WordCat s 𝒜).Carrier →+ (WordCat.mk [] : WordCat s 𝒜).Carrier)
    {a : (WordCat.mk [] : WordCat s 𝒜).Carrier} (h1 : F 1 = 0) (ha : F a ≠ 0) :
    ¬ ∃ f : (WordCat.mk [] : WordCat s 𝒜) ⟶ (WordCat.mk []), toMap f = F := by
  rintro ⟨f, rfl⟩
  obtain ⟨r, hr⟩ := exists_slot_eq a
  refine ha ?_
  have h := toMap_smul f r 1
  rw [Expression.smul_eq, mul_one, h1, smul_zero] at h
  rw [← hr]
  exact h

/-- The multiplication `B_s → R` is a morphism of degree `1`. -/
theorem exists_mu (i : ι) :
    ∃ f : (WordCat.mk [i] : WordCat s 𝒜) ⟶ (WordCat.mk []), toMap f 1 = 1 ∧
      toMap f ∈ homDegree (WordCat.mk [i] : WordCat s 𝒜) (WordCat.mk []) 1 := by
  have hmem : ((Expression.slot s (WordCat.mk [] : WordCat s 𝒜).word.get 0).comp
      (SlotTensor.mulAll s (WordCat.mk [i] : WordCat s 𝒜).word.get)).toAddMonoidHom ∈
        homDegree (WordCat.mk [i] : WordCat s 𝒜) (WordCat.mk []) 1 := by
    refine mem_homDegree.mpr ⟨fun r u => ?_, fun r u => ?_, fun d u hu => ?_⟩
    · change Expression.slot s _ 0 (SlotTensor.mulAll s _
        (Expression.slot s (WordCat.mk [i] : WordCat s 𝒜).word.get 0 r * u)) = _
      erw [map_mul, SlotTensor.mulAll_slotHom, map_mul]
      rfl
    · change Expression.slot s _ 0 (SlotTensor.mulAll s _
        (Expression.slot s (WordCat.mk [i] : WordCat s 𝒜).word.get (Fin.last _) r * u)) = _
      erw [map_mul, SlotTensor.mulAll_slotHom, map_mul]
      rfl
    · have h1 : SlotTensor.mulAll s (WordCat.mk [i] : WordCat s 𝒜).word.get u ∈ 𝒜 (d + 1) := by
        simp only [Expression.piece] at hu
        induction hu using AddSubgroup.closure_induction with
        | mem u hu =>
          obtain ⟨r, e, hr, he, rfl⟩ := hu
          erw [map_prod, Finset.prod_congr rfl fun k _ => SlotTensor.mulAll_slotHom s _ k (r k)]
          have h2 := SetLike.prod_mem_graded 𝒜 e r (F := Finset.univ) fun k _ => hr k
          rw [he] at h2
          rwa [show ((WordCat.mk [i] : WordCat s 𝒜).word.length : ℤ) = 1 from rfl] at h2
        | zero => erw [map_zero]; exact zero_mem _
        | add p q _ _ hp hq => erw [map_add]; exact add_mem hp hq
        | neg p _ hp => erw [map_neg]; exact neg_mem hp
      have h := Expression.slot_mem_piece s (WordCat.mk [] : WordCat s 𝒜).word.get 𝒜 0 h1
      change Expression.slot s (WordCat.mk [] : WordCat s 𝒜).word.get 0 (SlotTensor.mulAll s _ u) ∈ _
      simpa using h
  refine ⟨ofMap _ (mem_homSubgroup hmem), ?_, hmem⟩
  show Expression.slot s _ 0 (SlotTensor.mulAll s _ 1) = 1
  simp

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- `B_s` is generated by `1 ⊗ 1` as a bimodule: a map of bimodules that kills it is zero. -/
theorem eq_zero_of_apply_one_letter {i : ι}
    {Y : WordCat s 𝒜} {f : (WordCat.mk [i] : WordCat s 𝒜).Carrier →+ Y.Carrier}
    (hf : f ∈ homSubgroup (WordCat.mk [i] : WordCat s 𝒜) Y) (h : f 1 = 0) : f = 0 := by
  ext u
  have hu := Expression.closure_prod_slot s (WordCat.mk [i] : WordCat s 𝒜).word.get u
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨r, rfl⟩ := hu
    have e : (∏ k, Expression.slot s (WordCat.mk [i] : WordCat s 𝒜).word.get k (r k)) =
        r 0 • op (r (Fin.last _)) • (1 : (WordCat.mk [i] : WordCat s 𝒜).Carrier) := by
      rw [Expression.smul_eq, Expression.op_smul_eq, mul_one]
      exact Fin.prod_univ_two _
    rw [e, map_smul hf, map_op_smul hf, h, smul_zero, smul_zero]
    rfl
  | zero => exact map_zero f
  | add p q _ _ hp hq => rw [map_add, hp, hq]; exact add_zero _
  | neg p _ hp => rw [map_neg, hp]; exact neg_zero

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- `B_∅ = R` has nothing in a degree in which `R` has nothing. -/
theorem eq_zero_of_mem_piece_empty {d : ℤ} (hneg : ∀ a ∈ 𝒜 d, a = 0)
    {u : (WordCat.mk [] : WordCat s 𝒜).Carrier}
    (hu : u ∈ (WordCat.mk [] : WordCat s 𝒜).piece d) : u = 0 := by
  simp only [Expression.piece] at hu
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨r, e, hr, he, rfl⟩ := hu
    erw [Fin.prod_univ_one]
    erw [Fin.sum_univ_one] at he
    have h0 : r 0 = 0 := hneg _ (by have := hr 0; simp at he; rwa [he] at this)
    rw [h0]
    simp
  | zero => rfl
  | add p q _ _ hp hq => rw [hp, hq, add_zero]
  | neg p _ hp => rw [hp, neg_zero]

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An element that `s_i` fixes passes across the sign of `B_{s_i}`. -/
theorem slot_zero_eq_slot_last {i : ι} {r : R} (hr : s i r = r) :
    Expression.slot s (WordCat.mk [i] : WordCat s 𝒜).word.get 0 r =
      Expression.slot s (WordCat.mk [i] : WordCat s 𝒜).word.get (Fin.last _) r :=
  (SlotTensor.slotHom_castSucc_eq_succ (s := s)
    (x := (WordCat.mk [i] : WordCat s 𝒜).word.get) 0 hr : _)

/-- Multiplying all slots of an element of degree `d` gives degree `d + n` in `R`. -/
theorem mulAll_mem (X : WordCat s 𝒜) {d : ℤ} {u : X.Carrier} (hu : u ∈ X.piece d) :
    SlotTensor.mulAll s X.word.get u ∈ 𝒜 (d + X.word.length) := by
  simp only [Expression.piece] at hu
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨r, e, hr, he, rfl⟩ := hu
    erw [map_prod, Finset.prod_congr rfl fun k _ => SlotTensor.mulAll_slotHom s _ k (r k)]
    have h2 := SetLike.prod_mem_graded 𝒜 e r (F := Finset.univ) fun k _ => hr k
    rwa [he] at h2
  | zero => erw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => erw [map_add]; exact add_mem hp hq
  | neg p _ hp => erw [map_neg]; exact neg_mem hp

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An element of `B_∅` is the product of its slots, put in the slot. -/
theorem slot_mulAll (u : (WordCat.mk [] : WordCat s 𝒜).Carrier) :
    Expression.slot s _ 0
      (SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get u) = u := by
  obtain ⟨r, rfl⟩ := exists_slot_eq u
  erw [SlotTensor.mulAll_slotHom]

/-- An element `c` of degree `1` of `B_s` on which the two actions agree gives a morphism
`R → B_s` of degree `1` with `1 ↦ c`. -/
theorem exists_delta (i : ι) (c : (WordCat.mk [i] : WordCat s 𝒜).Carrier)
    (hc : c ∈ (WordCat.mk [i] : WordCat s 𝒜).piece 1) (hbal : ∀ r : R, r • c = op r • c) :
    ∃ f : (WordCat.mk [] : WordCat s 𝒜) ⟶ WordCat.mk [i], toMap f 1 = c ∧
      toMap f ∈ homDegree (WordCat.mk [] : WordCat s 𝒜) (WordCat.mk [i]) 1 := by
  have hmem : AddMonoidHom.mk'
      (fun u : (WordCat.mk [] : WordCat s 𝒜).Carrier =>
        SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get u • c)
      (fun u v => (congrArg (· • c) (map_add (SlotTensor.mulAll s
        (WordCat.mk [] : WordCat s 𝒜).word.get) u v)).trans (add_smul _ _ c)) ∈
        homDegree (WordCat.mk [] : WordCat s 𝒜) (WordCat.mk [i]) 1 := by
    refine mem_homDegree.mpr ⟨fun r u => ?_, fun r u => ?_, fun d u hu => ?_⟩
    · change SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get
        (Expression.slot s (WordCat.mk [] : WordCat s 𝒜).word.get 0 r * u) • c = r • _
      erw [map_mul, SlotTensor.mulAll_slotHom]
      exact mul_smul _ _ _
    · change SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get
        (Expression.slot s (WordCat.mk [] : WordCat s 𝒜).word.get (Fin.last _) r * u) • c =
          op r • SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get u • c
      erw [map_mul, SlotTensor.mulAll_slotHom]
      rw [mul_smul, smul_comm r, hbal r, smul_comm _ (op r)]
    · show SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get u • c ∈ _
      rw [Expression.smul_eq]
      exact Expression.mul_mem_piece s _ 𝒜 (i := d - 1) (j := 1) (by simp)
        (by have h := Expression.slot_mem_piece s (WordCat.mk [i] : WordCat s 𝒜).word.get 𝒜 0
              (mulAll_mem (WordCat.mk [] : WordCat s 𝒜) hu)
            simpa using h) hc
  refine ⟨ofMap _ (mem_homSubgroup hmem), ?_, hmem⟩
  show SlotTensor.mulAll s (WordCat.mk [] : WordCat s 𝒜).word.get 1 • c = c
  rw [map_one, one_smul]

/-- The maps of degree zero `B_s → R` kill `1`, as `R` has nothing in degree `-1`. -/
theorem homDegree_zero_apply_one (i : ι) (hneg : ∀ a ∈ 𝒜 (-1), a = 0)
    {f : (WordCat.mk [i] : WordCat s 𝒜).Carrier →+ (WordCat.mk [] : WordCat s 𝒜).Carrier}
    (hf : f ∈ homDegree (WordCat.mk [i] : WordCat s 𝒜) (WordCat.mk []) 0) : f 1 = 0 := by
  have h := (mem_homDegree.mp hf).2.2 _ 1 (one_mem_piece (WordCat.mk [i] : WordCat s 𝒜))
  exact eq_zero_of_mem_piece_empty hneg (by simpa using h)

/-- `B_(w ++ v)` is spanned by the `a ⊗ b`. -/
theorem ext_tmul' {X Y Z : WordCat s 𝒜} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ a b, toMap f (tmul X Y a b) = toMap g (tmul X Y a b)) : f = g :=
  hom_ext (ext_tmul h)

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- Elements of `R` pass across the tensor sign between two words. -/
theorem tmul_balanced (X Y : WordCat s 𝒜) (a : X.Carrier) (b : Y.Carrier) (r : R) :
    tmul X Y (op r • a) b = tmul X Y a (r • b) := by
  rw [tmul, tmul, Expression.op_smul_eq, Expression.smul_eq, map_mul, map_mul,
    Expression.inclLeft_slot_last]
  ring

/-- The degrees of `a` and `b` add up in `a ⊗ b`. -/
theorem tmul_mem {X Y : WordCat s 𝒜} {i j : ℤ} {a : X.Carrier} {b : Y.Carrier}
    (ha : a ∈ X.piece i) (hb : b ∈ Y.piece j) : tmul X Y a b ∈ (X.append Y).piece (i + j) :=
  tmul_mem_piece ha hb

/-- The tensor product of morphisms acts on the factors. -/
theorem toMap_tensorHom_tmul {X X' Y Y' : WordCat s 𝒜} (f : X ⟶ X') (g : Y ⟶ Y') (a : X.Carrier)
    (b : Y.Carrier) : toMap (f ⊗ₘ g) (tmul X Y a b) = tmul X' Y' (toMap f a) (toMap g b) :=
  toMap_tensorMap_tmul f g a b

/-- The tensor product of objects concatenates the words. -/
theorem tensor_word (X Y : WordCat s 𝒜) : (X ⊗ Y).word = X.word ++ Y.word :=
  rfl

/-- The unit is the empty word. -/
theorem unit_word : (𝟙_ (WordCat s 𝒜)).word = [] :=
  rfl

/-- A scalar times a morphism multiplies its values. -/
theorem toMap_smul_scalar {k : Type*} [CommRing k] [Algebra k R] {𝒜' : ℤ → Submodule k R}
    [GradedAlgebra 𝒜'] {X Y : WordCat s 𝒜'} (c : k) (f : X ⟶ Y) (u : X.Carrier) :
    toMap (c • f) u = algebraMap k R c • toMap f u :=
  rfl

end General

section Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- A root, a linear form, has degree `2` in `B_∅ = R` and `2 - 1` in `B_s`. -/
theorem root_mem_piece (i : B) :
    Expression.slot (simpleReflection P cs) ([] : List B).get 0 (simpleRoot P i) ∈
        WordCat.piece (WordCat.mk [] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) 2 ∧
      Expression.slot (simpleReflection P cs) [i].get 0 (simpleRoot P i) ∈
        WordCat.piece (WordCat.mk [i] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) 1 := by
  have h2 : simpleRoot P i ∈ SymmetricAlgebra.doubledIntGrading k (Module.Dual k h) 2 :=
    P.ι_root_mem_doubledIntGrading i
  refine ⟨?_, ?_⟩
  · have h := Expression.slot_mem_piece (simpleReflection P cs) ([] : List B).get
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)) 0 h2
    simpa using h
  · have h := Expression.slot_mem_piece (simpleReflection P cs) [i].get
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)) 0 h2
    simpa using h

/-- Each Bott–Samelson bimodule of a realization is the direct sum of its pieces. -/
theorem isInternal (w : List B) : DirectSum.IsInternal (WordCat.piece (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)))) :=
  WordCat.isInternal_piece (simpleReflection_mem_doubledIntGrading P cs) _

/-- The maps between two objects of the category of a realization are the sums of homogeneous
bimodule maps between their bimodules. -/
theorem hom_eq (w v : List B) :
    (BSBim.obj P cs w ⟶ BSBim.obj P cs v) = ↥(WordCat.homSubgroup (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)))
      (WordCat.mk v : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)))) :=
  rfl

/-- The morphisms of degree `n` are the bimodule maps of degree `n`, each set of morphisms is
their direct sum and composition adds the degrees. -/
theorem mem_degree (w v : List B) (n : ℤ)
    (f : (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk v) :
    (show BSBim.obj P cs w ⟶ BSBim.obj P cs v from f) ∈
        BSBim.degree P cs (BSBim.obj P cs w) (BSBim.obj P cs v) n ↔
      toMap f ∈ homDegree (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) (WordCat.mk v) n :=
  Iff.rfl

/-- Each set of morphisms is the direct sum of those of each degree. -/
theorem isInternal_degree (X Y : BSBim P cs) : DirectSum.IsInternal (BSBim.degree P cs X Y) :=
  (BSBim P cs).str.2.2.2.2.2.2.2.1 X Y

/-- Every object is that of a word. -/
theorem exists_eq_obj (X : BSBim P cs) : ∃ w, X = BSBim.obj P cs w :=
  ⟨_, rfl⟩

/-- The tensor product concatenates the words, and the unit is `B_∅`. -/
theorem obj_append (w v : List B) :
    BSBim.obj P cs w ⊗ BSBim.obj P cs v = BSBim.obj P cs (w ++ v) ∧
      𝟙_ (BSBim P cs : Type _) = BSBim.obj P cs [] :=
  ⟨rfl, rfl⟩

/-- In the category a tensor product of morphisms sends `a ⊗ b` to the tensor of the values. -/
theorem obj_tensorHom_tmul {w w' v v' : List B}
    (f : BSBim.obj P cs w ⟶ BSBim.obj P cs w') (g : BSBim.obj P cs v ⟶ BSBim.obj P cs v')
    (a : WordCat.Carrier (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))))
    (b : WordCat.Carrier (WordCat.mk v : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)))) :
    toMap (show (WordCat.mk (w ++ v) : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk (w' ++ v') from f ⊗ₘ g)
        (tmul (WordCat.mk w) (WordCat.mk v) a b) =
      tmul (WordCat.mk w') (WordCat.mk v')
        (toMap (show (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk w' from f) a)
        (toMap (show (WordCat.mk v : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk v' from g) b) :=
  toMap_tensorHom_tmul
    (show (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk w' from f)
    (show (WordCat.mk v : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk v' from g) a b

/-- A morphism of degree `n` out of `B_w` sends `1 ⊗ ⋯ ⊗ 1` into degree `n - |w|`. -/
theorem obj_apply_one_mem {w v : List B} {n : ℤ} {f : BSBim.obj P cs w ⟶ BSBim.obj P cs v}
    (hf : f ∈ BSBim.degree P cs (BSBim.obj P cs w) (BSBim.obj P cs v) n) :
    toMap (show (WordCat.mk w : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk v from f) 1 ∈
      WordCat.piece (WordCat.mk v : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) (-(w.length : ℤ) + n) :=
  (mem_homDegree.mp hf).2.2 _ 1 (one_mem_piece _)

/-- There is no morphism `B_s → R` of degree below `1`: the shift of `B_s` is `1`, not `-1`. -/
theorem degree_letter_unit_eq_zero {i : B} {n : ℤ} (hn : n < 1)
    {f : BSBim.obj P cs [i] ⟶ BSBim.obj P cs []}
    (hf : f ∈ BSBim.degree P cs (BSBim.obj P cs [i]) (BSBim.obj P cs []) n) : f = 0 := by
  refine hom_ext (Y := (WordCat.mk [] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)))) ?_
  have h1 : toMap (show (WordCat.mk [i] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk [] from f) 1 = 0 :=
    eq_zero_of_mem_piece_empty
      (fun a ha => SymmetricAlgebra.eq_zero_of_mem_doubledIntGrading_of_neg (by simp; omega) ha)
      (obj_apply_one_mem P cs hf)
  exact eq_zero_of_apply_one_letter (toMap_mem _) h1

/-- A morphism out of `B_s` takes `r` and its mirror `op r` to the same value, for an invariant
`r`: the sign of `B_s` is over the invariants of `s`. -/
theorem obj_invariant_slides {i : B} {v : List B}
    {r : SymmetricAlgebra k (Module.Dual k h)} (hr : simpleReflection P cs i r = r)
    (f : BSBim.obj P cs [i] ⟶ BSBim.obj P cs v) :
    toMap (show (WordCat.mk [i] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk v from f) (r • 1) =
      op r • toMap (show (WordCat.mk [i] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk v from f) 1 := by
  rw [← toMap_op_smul]
  congr 1
  rw [Expression.smul_eq, Expression.op_smul_eq]
  exact congrArg (· * _) (slot_zero_eq_slot_last
    (𝒜 := SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)) hr)

/-- The morphisms of degree `n` of the unit are the multiplications by `R_n`: `B_∅ = R`. -/
theorem end_unit_degree (n : ℤ) :
    (∀ a ∈ SymmetricAlgebra.doubledIntGrading k (Module.Dual k h) n,
      ∃ f ∈ BSBim.degree P cs (BSBim.obj P cs []) (BSBim.obj P cs []) n,
        ∀ u, toMap (show (WordCat.mk [] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk [] from f) u = a • u) ∧
      ∀ f ∈ BSBim.degree P cs (BSBim.obj P cs []) (BSBim.obj P cs []) n,
        ∃ a ∈ SymmetricAlgebra.doubledIntGrading k (Module.Dual k h) n,
          ∀ u, toMap (show (WordCat.mk [] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk [] from f) u = a • u := by
  refine ⟨fun a ha => ?_, fun f hf => ?_⟩
  · refine ⟨ofMap (DistribSMul.toAddMonoidHom _ a) (mem_homSubgroup (n := n) ?_), ?_, fun _ => rfl⟩
    all_goals exact mulBy_mem_homDegree ha
  · have h1 := mulAll_mem _ (obj_apply_one_mem P cs hf)
    refine ⟨_, by simpa using h1, fun u => ?_⟩
    obtain ⟨a, ha⟩ := end_empty (show (WordCat.mk [] : WordCat (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h))) ⟶ WordCat.mk [] from f)
    rw [ha, ha]
    congr 1
    rw [Expression.smul_eq, mul_one]
    exact (SlotTensor.mulAll_slotHom _ _ _ _).symm

end Realization

section Example

open CoxeterMatrix.Realization

/-- For `A₁` over `ℚ` the multiplication is a nonzero morphism `B_s → R` of degree `1`, and
there is none of degree zero with that value. -/
theorem rankOne_exists_mu :
    (∃ f : (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ))) ⟶ WordCat.mk [], toMap f 1 = 1) ∧
      ∀ f ∈ homDegree (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)))
        (WordCat.mk []) 0, f 1 = 0 := by
  refine ⟨?_, fun f hf => homDegree_zero_apply_one 0 (fun a ha => ?_) hf⟩
  · obtain ⟨f, hf, -⟩ := exists_mu
      (s := simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
      (𝒜 := SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)) (0 : Fin 1)
    exact ⟨f, hf⟩
  · exact SymmetricAlgebra.eq_zero_of_mem_doubledIntGrading_of_neg (by norm_num) ha

/-- For `A₁` over `ℚ` the multiplication `B_s → R` is of degree `1` in the category. -/
theorem rankOne_exists_degree_one :
    ∃ f : BSBim.obj rankOne (CoxeterMatrix.A 1).toCoxeterSystem [0] ⟶
        BSBim.obj rankOne (CoxeterMatrix.A 1).toCoxeterSystem [],
      f ≠ 0 ∧ f ∈ BSBim.degree rankOne (CoxeterMatrix.A 1).toCoxeterSystem _ _ 1 := by
  obtain ⟨f, h1, hd⟩ := exists_mu
    (s := simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
    (𝒜 := SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)) (0 : Fin 1)
  refine ⟨f, fun h0 => ?_, hd⟩
  have h0' : toMap f 1 = 0 := by
    rw [show f = 0 from h0]
    rfl
  have h2 := congrArg (SlotTensor.mulAll (simpleReflection rankOne
    (CoxeterMatrix.A 1).toCoxeterSystem) ([] : List (Fin 1)).get) (h0'.symm.trans h1)
  erw [map_zero, map_one] at h2
  exact zero_ne_one h2

/-- For `A₁` over `ℚ` there is a nonzero morphism `R → B_s` of degree `1`, with
`1 ↦ α ⊗ 1 + 1 ⊗ α`: over the invariants, not over `ℚ`, the two actions agree on this element. -/
theorem rankOne_exists_degree_one_from_unit :
    ∃ f : BSBim.obj rankOne (CoxeterMatrix.A 1).toCoxeterSystem [] ⟶
        BSBim.obj rankOne (CoxeterMatrix.A 1).toCoxeterSystem [0],
      f ≠ 0 ∧ f ∈ BSBim.degree rankOne (CoxeterMatrix.A 1).toCoxeterSystem _ _ 1 := by
  let S := simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem
  let 𝒢 := SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)
  let w : Fin 1 → Fin 1 := (WordCat.mk [0] : WordCat S 𝒢).word.get
  let a := simpleRoot rankOne (0 : Fin 1)
  let c : (WordCat.mk [0] : WordCat S 𝒢).Carrier :=
    Expression.slot S w 0 a + Expression.slot S w (Fin.last _) a
  have hfix : ∀ r, S 0 r = r → Expression.slot S w 0 r = Expression.slot S w (Fin.last _) r :=
    fun r hr => slot_zero_eq_slot_last (𝒜 := 𝒢) hr
  have ha2 : S 0 (a * a) = a * a := by
    have hroot : S 0 a = -a :=
      rankOne_polyAction_simple_root (cs := (CoxeterMatrix.A 1).toCoxeterSystem)
    rw [map_mul, hroot, neg_mul_neg]
  have hbal : ∀ r : SymmetricAlgebra ℚ (Module.Dual ℚ ℚ), r • c = op r • c := by
    intro r
    induction r using SymmetricAlgebra.induction with
    | algebraMap q =>
      exact smul_eq_op_smul _ c fun i =>
        simpleReflection_algebraMap rankOne (CoxeterMatrix.A 1).toCoxeterSystem i q
    | ι φ =>
      have hφ : SymmetricAlgebra.ι ℚ _ φ =
          algebraMap ℚ (SymmetricAlgebra ℚ (Module.Dual ℚ ℚ)) (φ 1 / rankOne.root 0 1) * a := by
        rw [← Algebra.smul_def]
        simp only [a, simpleRoot]
        rw [← _root_.map_smul]
        refine congrArg _ (LinearMap.ext_ring ?_)
        simp [rankOne]
      have hq := smul_eq_op_smul (WordCat.mk [0] : WordCat S 𝒢) c (fun i =>
        simpleReflection_algebraMap rankOne (CoxeterMatrix.A 1).toCoxeterSystem i
          (φ 1 / rankOne.root 0 1))
      have hroot2 : a • c = op a • c := by
        rw [Expression.smul_eq, Expression.op_smul_eq]
        show Expression.slot S w 0 a * (_ + _) = Expression.slot S w (Fin.last _) a * (_ + _)
        have h2 := hfix _ ha2
        rw [map_mul, map_mul] at h2
        linear_combination h2
      rw [hφ, mul_smul, hroot2, smul_comm, hq, op_mul, mul_smul]
    | mul p q hp hq => rw [mul_smul, hq, smul_comm, hp, op_mul, mul_smul]
    | add p q hp hq => rw [add_smul, hp, hq, op_add, add_smul]
  have ha : a ∈ 𝒢 2 := rankOne.ι_root_mem_doubledIntGrading 0
  have hc : c ∈ (WordCat.mk [0] : WordCat S 𝒢).piece 1 :=
    add_mem (by simpa using Expression.slot_mem_piece S w 𝒢 0 ha)
      (by simpa using Expression.slot_mem_piece S w 𝒢 (Fin.last _) ha)
  obtain ⟨f, h1, hd⟩ := exists_delta (s := S) (𝒜 := 𝒢) (0 : Fin 1) c hc hbal
  refine ⟨f, fun h0 => ?_, hd⟩
  have h0' : toMap f 1 = 0 := by
    rw [show f = 0 from h0]
    rfl
  have h2 := congrArg (SlotTensor.mulAll S w) (h0'.symm.trans h1)
  erw [map_zero, map_add, SlotTensor.mulAll_slotHom, SlotTensor.mulAll_slotHom] at h2
  have h3 := congrArg (pointEval (1 : ℚ)) h2
  simp [a, simpleRoot, rankOne] at h3
  norm_num at h3

/-- For `A₁` over `ℚ` the element `1 ⊗ 1` of `B_s` has degree `-1`. -/
theorem rankOne_one_mem_piece :
    (1 : WordCat.Carrier (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)))) ∈
      WordCat.piece (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ))) (-1) :=
  one_mem_piece _

/-- For `A₁` over `ℚ` the root acts differently on the two sides of `B_s`. -/
theorem rankOne_root_actions :
    simpleRoot rankOne (0 : Fin 1) • (1 : WordCat.Carrier (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)))) ≠
      op (simpleRoot rankOne (0 : Fin 1)) • (1 : WordCat.Carrier (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)))) := by
  refine smul_one_ne_op_smul_one
    (s := simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem) (0 : Fin 1) ?_
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  exact simpleReflection_simpleRoot_ne rankOne (CoxeterMatrix.A 1).toCoxeterSystem 0

/-- For `A₁` over `ℚ` the objects `B_s` and `R` are not isomorphic, by maps of any degrees. -/
theorem rankOne_isEmpty_iso :
    IsEmpty (BSBim.obj rankOne (CoxeterMatrix.A 1).toCoxeterSystem [0] ≅
      BSBim.obj rankOne (CoxeterMatrix.A 1).toCoxeterSystem []) := by
  refine ⟨fun e => rankOne_root_actions ?_⟩
  let e' : (WordCat.mk [0] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ))) ≅ WordCat.mk [] := e
  have h : ∀ (r : SymmetricAlgebra ℚ (Module.Dual ℚ ℚ))
      (u : WordCat.Carrier (WordCat.mk [] : WordCat
        (simpleReflection rankOne (CoxeterMatrix.A 1).toCoxeterSystem)
        (SymmetricAlgebra.doubledIntGrading ℚ (Module.Dual ℚ ℚ)))),
      r • u = op r • u := fun r u => rfl
  have hu : toMap e'.inv (toMap e'.hom 1) = 1 :=
    DFunLike.congr_fun (congrArg toMap e'.hom_inv_id) 1
  rw [← hu, ← map_smul (toMap_mem e'.inv), ← map_op_smul (toMap_mem e'.inv), h]

end Example

end CategorySanity

end BottSamelsonBimodule
