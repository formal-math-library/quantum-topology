/-
Tests of the maps on cohomology with compact supports.
-/
import Canon.AlgebraicTopology.CompactSupportCohomology.Sanity
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Published3.AlgebraicTopology.CompactSupportMaps
import Canon.Topology.ProperMap.Sanity

/-!
# Maps on cohomology with compact supports, tested

* Forgetting supports is bijective on a compact space; on the real line it is not onto in degree
  zero and not injective in degree one.
* The extension of a class along an open embedding restricts to the class and vanishes outside a
  compact subset; it is functorial, and in degree zero it is the extension of functions by zero.
* The pull-back along a proper map is functorial and compatible with that of cohomology and, by base
  change, with extensions.  The map to the quotient by a finite group is an example.
-/

namespace Published3.CompactSupportMapsSanity

universe u v w

open AlgebraicTopology TopologicalSpace Topology CompactSupport

variable {R : Type w} [CommRing R] {U V X Y Z : Type u} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Type v} [AddCommGroup A] [Module R A]

/-! ### Forgetting supports -/

/-- Value.  A class that comes from the compact subset `K` goes to the class of the same cocycles.
-/
theorem toCohomology_ι (q : ℕ) (K : Compacts X) (c : relativeCohomology R X A (K : Set X)ᶜ q) :
    toCohomology R A q (compactSupportCohomology.ι R A q K c) =
      relativeCohomology.forget R X A (K : Set X)ᶜ q c :=
  compactSupportCohomology.lift_ι ..

/-- On a compact space all classes have compact support. -/
theorem bijective_toCohomology [CompactSpace X] (q : ℕ) :
    Function.Bijective (toCohomology (X := X) R A q) := by
  have h : ((⊤ : Compacts X) : Set X)ᶜ = ∅ := by rw [Compacts.coe_top, Set.compl_univ]
  have e := relativeCohomology.forget_empty_bijective R A h q
  have e' := CompactSupportCohomologySanity.bijective_ι_top (R := R) (A := A) (X := X) q
  have : (toCohomology R A q) ∘ (compactSupportCohomology.ι R A q (⊤ : Compacts X)) =
      relativeCohomology.forget R X A ((⊤ : Compacts X) : Set X)ᶜ q :=
    funext (toCohomology_ι q ⊤)
  exact (Function.Bijective.of_comp_iff _ e').1 (this ▸ e)

/-- On the real line the constant functions have no compact support, and the class of `H_c^1` goes
to zero. -/
theorem toCohomology_real [Nontrivial A] :
    ¬ Function.Surjective (toCohomology (X := ℝ) R A 0) ∧
      ¬ Function.Injective (toCohomology (X := ℝ) R A 1) := by
  constructor
  · intro h
    have h0 := CompactSupportCohomologySanity.subsingleton_zero_real R A
    have h1 : Subsingleton (singularCohomologyB R ℝ A 0) := h.subsingleton
    have := (singularCohomologyZeroEquivOfPathConnected R ℝ A).symm.injective.subsingleton
    exact not_subsingleton A this
  · intro h
    have := subsingleton_singularCohomology_of_contractibleSpace R ℝ A one_ne_zero
    exact CompactSupportCohomologySanity.not_subsingleton_one_real R A h.subsingleton

/-! ### Open embeddings -/

/-- Value.  The extension of the restriction to `U` of a class relative to the complement of a
compact subset of `U` is that class. -/
theorem openMap_ι_map [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ) (K : Compacts U)
    (c : relativeCohomology R X A (K.map i i.continuous : Set X)ᶜ q) :
    openMap R A i hi q (compactSupportCohomology.ι R A q K
      (relativeCohomology.map R A q i (mapsTo_compl_map hi.injective K) c)) =
      compactSupportCohomology.ι R A q (K.map i i.continuous) c := by
  refine (compactSupportCohomology.lift_ι ..).trans ?_
  exact congrArg (compactSupportCohomology.ι R A q (K.map i i.continuous))
    ((bijective_map_compl_map R A i hi q K).1 (map_compactExcision R A i hi q K _))

/-- Every class with compact support on `U` is the restriction of a class on `X` relative to the
complement of a compact subset of `U`. -/
theorem exists_eq_ι_map [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (z : compactSupportCohomology R U A q) :
    ∃ (K : Compacts U) (c : relativeCohomology R X A (K.map i i.continuous : Set X)ᶜ q),
      compactSupportCohomology.ι R A q K
        (relativeCohomology.map R A q i (mapsTo_compl_map hi.injective K) c) = z := by
  obtain ⟨K, c, rfl⟩ := compactSupportCohomology.exists_eq_ι q z
  exact ⟨K, compactExcision R A i hi q K c, by rw [map_compactExcision]⟩

/-- The restriction of the extended class to `U` is the class itself. -/
theorem map_toCohomology_openMap [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (z : compactSupportCohomology R U A q) :
    singularCohomologyB.map R A q i (toCohomology R A q (openMap R A i hi q z)) =
      toCohomology R A q z := by
  obtain ⟨K, c, rfl⟩ := exists_eq_ι_map i hi q z
  rw [openMap_ι_map, toCohomology_ι, toCohomology_ι]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The extended class is zero outside a compact subset of `U`. -/
theorem exists_restrict_openMap_eq_zero [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (z : compactSupportCohomology R U A q) :
    ∃ K : Compacts U, singularCohomologyB.map R A q
      ((ContinuousMap.id X).restrict (K.map i i.continuous : Set X)ᶜ)
        (toCohomology R A q (openMap R A i hi q z)) = 0 := by
  obtain ⟨K, c, rfl⟩ := exists_eq_ι_map i hi q z
  refine ⟨K, ?_⟩
  rw [openMap_ι_map, toCohomology_ι]
  exact relativeCohomology.map_restrict_forget R A _ q c

/-- The extension along the identity is the identity. -/
theorem openMap_id [T2Space X] (h : IsOpenEmbedding (ContinuousMap.id X)) (q : ℕ) :
    openMap R A (ContinuousMap.id X) h q = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨K, c, rfl⟩ := exists_eq_ι_map (ContinuousMap.id X) h q z
  rw [openMap_ι_map, LinearMap.id_apply]
  exact (compactSupportCohomology.ι_apply_complRestrict q (K := K.map _ _) (L := K)
    (Set.image_id _).le c).symm

/-- Extensions compose. -/
theorem openMap_comp [T2Space X] [T2Space Y] (j : C(X, Y)) (hj : IsOpenEmbedding j) (i : C(U, X))
    (hi : IsOpenEmbedding i) (hji : IsOpenEmbedding (j.comp i)) (q : ℕ) :
    openMap R A (j.comp i) hji q = (openMap R A j hj q).comp (openMap R A i hi q) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨K, c, rfl⟩ := exists_eq_ι_map (j.comp i) hji q z
  have hK : (K.map (j.comp i) (j.comp i).continuous : Set Y) ⊆
      (K.map i i.continuous).map j j.continuous := (Set.image_comp j i K).le
  have e : relativeCohomology.map R A q (j.comp i) (mapsTo_compl_map hji.injective K) c =
      relativeCohomology.map R A q i (mapsTo_compl_map hi.injective K)
        (relativeCohomology.map R A q j (mapsTo_compl_map hj.injective (K.map i i.continuous))
          (relativeCohomology.complRestrict R A q hK c)) := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  rw [openMap_ι_map, e, LinearMap.comp_apply, openMap_ι_map, openMap_ι_map]
  exact (compactSupportCohomology.ι_apply_complRestrict q hK c).symm

/-- The value at a point of a class of degree zero on a totally disconnected space, for a class that
is pulled back along a continuous map. -/
theorem singularCohomologyZeroEquivFun_map [TotallyDisconnectedSpace U] [TotallyDisconnectedSpace X]
    (i : C(U, X)) (c : singularCohomologyB R X A 0) (u : U) :
    singularCohomologyZeroEquivFun R U A eq_of_joined_of_totallyDisconnectedSpace
        (singularCohomologyB.map R A 0 i c) u =
      singularCohomologyZeroEquivFun R X A eq_of_joined_of_totallyDisconnectedSpace c (i u) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rfl

/-- Example.  On totally disconnected spaces the classes of degree zero are functions, and the
extended function has the old values on `U` and is zero outside `U`. -/
theorem openMap_zero_apply [T2Space X] [TotallyDisconnectedSpace U] [TotallyDisconnectedSpace X]
    (i : C(U, X)) (hi : IsOpenEmbedding i) (z : compactSupportCohomology R U A 0) :
    (∀ u, singularCohomologyZeroEquivFun R X A eq_of_joined_of_totallyDisconnectedSpace
        (toCohomology R A 0 (openMap R A i hi 0 z)) (i u) =
      singularCohomologyZeroEquivFun R U A eq_of_joined_of_totallyDisconnectedSpace
        (toCohomology R A 0 z) u) ∧
    ∀ x ∉ Set.range i, singularCohomologyZeroEquivFun R X A
        eq_of_joined_of_totallyDisconnectedSpace (toCohomology R A 0 (openMap R A i hi 0 z)) x =
      0 := by
  constructor
  · intro u
    rw [← singularCohomologyZeroEquivFun_map, map_toCohomology_openMap]
  · intro x hx
    obtain ⟨K, hK⟩ := exists_restrict_openMap_eq_zero i hi 0 z
    have hxK : x ∈ (K.map i i.continuous : Set X)ᶜ := fun h => hx (Set.image_subset_range _ _ h)
    have h := singularCohomologyZeroEquivFun_map
      ((ContinuousMap.id X).restrict (K.map i i.continuous : Set X)ᶜ)
      (toCohomology R A 0 (openMap R A i hi 0 z)) ⟨x, hxK⟩
    rw [hK, map_zero] at h
    exact h.symm

/-! ### Proper maps -/

/-- Value.  The pull-back of a class that comes from the compact subset `L` comes from `f⁻¹(L)`. -/
theorem properMap_ι (f : C(X, Y)) (hf : f.IsProper) (q : ℕ) (L : Compacts Y)
    (c : relativeCohomology R Y A (L : Set Y)ᶜ q) :
    properMap R A f hf q (compactSupportCohomology.ι R A q L c) =
      compactSupportCohomology.ι R A q (properPreimage f hf L)
        (relativeCohomology.map R A q f (mapsTo_compl_properPreimage f hf L) c) :=
  compactSupportCohomology.lift_ι ..

/-- The pull-back along a proper map is that of cohomology. -/
theorem toCohomology_properMap (f : C(X, Y)) (hf : f.IsProper) (q : ℕ)
    (z : compactSupportCohomology R Y A q) :
    toCohomology R A q (properMap R A f hf q z) =
      singularCohomologyB.map R A q f (toCohomology R A q z) := by
  obtain ⟨L, c, rfl⟩ := compactSupportCohomology.exists_eq_ι q z
  rw [properMap_ι, toCohomology_ι, toCohomology_ι]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The pull-back along the identity is the identity. -/
theorem properMap_id (h : (ContinuousMap.id X).IsProper) (q : ℕ) :
    properMap R A (ContinuousMap.id X) h q = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨L, c, rfl⟩ := compactSupportCohomology.exists_eq_ι q z
  rw [properMap_ι, LinearMap.id_apply]
  exact compactSupportCohomology.ι_apply_complRestrict q (K := L)
    (L := properPreimage (ContinuousMap.id X) h L) (show (L : Set X) ⊆ L from subset_rfl) c

/-- Pull-backs compose. -/
theorem properMap_comp (g : C(Y, Z)) (hg : g.IsProper) (f : C(X, Y)) (hf : f.IsProper)
    (hgf : (g.comp f).IsProper) (q : ℕ) :
    properMap R A (g.comp f) hgf q = (properMap R A f hf q).comp (properMap R A g hg q) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨L, c, rfl⟩ := compactSupportCohomology.exists_eq_ι q z
  rw [properMap_ι, LinearMap.comp_apply, properMap_ι, properMap_ι]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- **Base change.**  Let `f : X → Y` be proper, `V` open in `Y` and `U` its preimage, with the
proper map `g : U → V`.  Extending a class from `V` to `Y` and pulling it back to `X` is the same as
pulling it back to `U` and extending it to `X`. -/
theorem properMap_openMap [T2Space X] [T2Space Y] (f : C(X, Y)) (hf : f.IsProper) (j : C(V, Y))
    (hj : IsOpenEmbedding j) (i : C(U, X)) (hi : IsOpenEmbedding i) (g : C(U, V)) (hg : g.IsProper)
    (h : f.comp i = j.comp g) (hU : Set.range i = f ⁻¹' Set.range j) (q : ℕ)
    (z : compactSupportCohomology R V A q) :
    properMap R A f hf q (openMap R A j hj q z) = openMap R A i hi q (properMap R A g hg q z) := by
  obtain ⟨K, c, rfl⟩ := exists_eq_ι_map j hj q z
  have hK : (properPreimage f hf (K.map j j.continuous) : Set X) ⊆
      (properPreimage g hg K).map i i.continuous := by
    rintro x ⟨v, hv, hvx⟩
    obtain ⟨u, rfl⟩ : x ∈ Set.range i := hU ▸ ⟨v, hvx⟩
    exact ⟨u, show g u ∈ (K : Set V) from
      hj.injective (hvx.trans (DFunLike.congr_fun h u)) ▸ hv, rfl⟩
  have hm : Set.MapsTo (j.comp g) (properPreimage g hg K : Set U)ᶜ
      (K.map j j.continuous : Set Y)ᶜ := fun u hu => mapsTo_compl_map hj.injective K (mapsTo_compl_properPreimage g hg K hu)
  have e : relativeCohomology.map R A q g (mapsTo_compl_properPreimage g hg K)
        (relativeCohomology.map R A q j (mapsTo_compl_map hj.injective K) c) =
      relativeCohomology.map R A q i (mapsTo_compl_map hi.injective (properPreimage g hg K))
        (relativeCohomology.complRestrict R A q hK (relativeCohomology.map R A q f
          (mapsTo_compl_properPreimage f hf (K.map j j.continuous)) c)) := by
    rw [relativeCohomology.map_map R A q j g _ _ c hm,
      relativeCohomology.map_congr R A q hm (h ▸ hm) h.symm]
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  rw [openMap_ι_map, properMap_ι, properMap_ι, e, openMap_ι_map]
  exact (compactSupportCohomology.ι_apply_complRestrict q hK _).symm

/-! ### Quotients by finite groups -/

variable (G : Type*) [Group G] [Finite G] [MulAction G X] [ContinuousConstSMul G X]

variable (X) in
/-- The map from a space to its quotient by a group. -/
def orbitMap : C(X, MulAction.orbitRel.Quotient G X) :=
  ⟨fun x => Quotient.mk _ x, continuous_quotient_mk'⟩

/-- The map to the quotient by a finite group is proper, so that classes with compact support can be
pulled back along it. -/
theorem isProper_orbitMap : (orbitMap X G).IsProper := by
  refine ContinuousMap.isProper_of_isProperMap _
    (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨(orbitMap X G).continuous, ?_, ?_⟩)
  · intro C hC
    refine (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G X)).isClosed_preimage.1 ?_
    have h := MulAction.quotient_preimage_image_eq_union_mul (G := G) C
    exact h ▸ isClosed_iUnion_of_finite fun g => isClosedMap_smul g C hC
  · intro y
    induction y using Quotient.inductionOn with
    | h x =>
      have h : orbitMap X G ⁻¹' {Quotient.mk _ x} = MulAction.orbit G x :=
        Set.ext fun x' => Quotient.eq
      exact h ▸ (Set.finite_range _).isCompact

/-- A class that is pulled back from the quotient is invariant. -/
theorem map_smul_properMap_orbitMap (g : G) (q : ℕ)
    (z : compactSupportCohomology R (MulAction.orbitRel.Quotient G X) A q) :
    singularCohomologyB.map R A q ⟨(g • · : X → X), continuous_const_smul g⟩
        (toCohomology R A q (properMap R A (orbitMap X G) (isProper_orbitMap G) q z)) =
      toCohomology R A q (properMap R A (orbitMap X G) (isProper_orbitMap G) q z) := by
  have h : (orbitMap X G).comp ⟨(g • · : X → X), continuous_const_smul g⟩ = orbitMap X G :=
    ContinuousMap.ext fun x => Quotient.sound ⟨g, rfl⟩
  rw [toCohomology_properMap, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h]

end Published3.CompactSupportMapsSanity
