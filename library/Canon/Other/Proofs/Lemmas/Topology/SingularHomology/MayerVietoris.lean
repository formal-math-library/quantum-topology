import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Reduced singular homology and the Mayer–Vietoris connecting map

Reduced homology as cycles modulo boundaries, its agreement with singular homology in positive
degree, homotopy invariance, and for an open cover by two sets the connecting homomorphism with
its kernel and image.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Canon

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The reduced cycles: chains of points with coefficient sum zero in degree zero, and the kernel
of the boundary above. -/
def reducedCycles (X : Type) [TopologicalSpace X] : (n : ℕ) → AddSubgroup (singularChains X n)
  | 0 => (chainAugmentation X).ker
  | n + 1 => singularCycles X n

lemma singularBoundary_mem_reducedCycles : ∀ {n : ℕ} (c : singularChains X (n + 1)),
    singularBoundary X n c ∈ reducedCycles X n
  | 0, c => chainAugmentation_boundary c
  | _ + 1, c => singularBoundary_boundary c

lemma pushChain_mem_reducedCycles (f : C(X, Y)) : ∀ {n : ℕ} {c : singularChains X n},
    c ∈ reducedCycles X n → pushChain f n c ∈ reducedCycles Y n
  | 0, c, hc => (chainAugmentation_pushChain f c).trans hc
  | n + 1, c, hc => by
    show singularBoundary Y n (pushChain f (n + 1) c) = 0
    rw [← pushChain_singularBoundary, show singularBoundary X n c = 0 from hc, map_zero]

/-- The boundaries, as a subgroup of the reduced cycles. -/
def reducedBoundaries (X : Type) [TopologicalSpace X] (n : ℕ) : AddSubgroup (reducedCycles X n) :=
  (singularBoundary X n).range.addSubgroupOf (reducedCycles X n)

lemma mem_reducedBoundaries {n : ℕ} {z : reducedCycles X n} :
    z ∈ reducedBoundaries X n ↔ ∃ w, singularBoundary X n w = z :=
  Iff.rfl

/-- Reduced singular homology, as reduced cycles modulo boundaries. -/
abbrev ReducedHomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  reducedCycles X n ⧸ reducedBoundaries X n

variable {n : ℕ}

/-- The class of a reduced cycle. -/
def reducedClass : reducedCycles X n →+ ReducedHomology X n :=
  QuotientAddGroup.mk' _

lemma reducedClass_surjective : Function.Surjective (reducedClass (X := X) (n := n)) :=
  QuotientAddGroup.mk'_surjective _

lemma reducedClass_eq_zero {z : reducedCycles X n} :
    reducedClass z = 0 ↔ ∃ w, singularBoundary X n w = z :=
  (QuotientAddGroup.eq_zero_iff z).trans mem_reducedBoundaries

lemma reducedClass_eq_of_sub_eq {a b : reducedCycles X n} {w : singularChains X (n + 1)}
    (h : singularBoundary X n w = (a : singularChains X n) - b) :
    reducedClass a = reducedClass b := by
  rw [← sub_eq_zero, ← map_sub, reducedClass_eq_zero]
  exact ⟨w, h⟩

/-- The map induced on reduced cycles. -/
def reducedCyclesMap (f : C(X, Y)) (n : ℕ) : reducedCycles X n →+ reducedCycles Y n :=
  ((pushChain f n).comp (reducedCycles X n).subtype).codRestrict _
    fun z ↦ pushChain_mem_reducedCycles f z.2

/-- The map induced on reduced homology. -/
def reducedMap (f : C(X, Y)) (n : ℕ) : ReducedHomology X n →+ ReducedHomology Y n :=
  QuotientAddGroup.map _ _ (reducedCyclesMap f n) fun z hz ↦ by
    obtain ⟨w, hw⟩ := mem_reducedBoundaries.1 hz
    exact mem_reducedBoundaries.2
      ⟨pushChain f (n + 1) w, by rw [← pushChain_singularBoundary, hw]; rfl⟩

lemma reducedMap_reducedClass (f : C(X, Y)) (z : reducedCycles X n) :
    reducedMap f n (reducedClass z) = reducedClass (reducedCyclesMap f n z) := rfl

lemma reducedMap_comp (g : C(Y, Z)) (f : C(X, Y)) (a : ReducedHomology X n) :
    reducedMap (g.comp f) n a = reducedMap g n (reducedMap f n a) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  simp only [reducedMap_reducedClass]
  exact congrArg reducedClass (Subtype.ext (pushChain_comp g f z.1))

lemma reducedMap_id (a : ReducedHomology X n) : reducedMap (ContinuousMap.id X) n a = a := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  rw [reducedMap_reducedClass]
  exact congrArg reducedClass (Subtype.ext (pushChain_id z.1))

/-- In positive degree reduced homology is singular homology. -/
def reducedHomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    ReducedHomology X (n + 1) ≃+ singularHomology (n + 1) X :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift (reducedBoundaries X (n + 1))
      (cycleClass X n : reducedCycles X (n + 1) →+ singularHomology (n + 1) X) fun z hz ↦
      (cycleClass_eq_zero_iff z).2 (mem_reducedBoundaries.1 hz))
    ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ by
      obtain ⟨z, rfl⟩ := reducedClass_surjective a
      exact reducedClass_eq_zero.2 ((cycleClass_eq_zero_iff z).1 ha),
    fun h ↦ by
      obtain ⟨z, rfl⟩ := cycleClass_surjective h
      exact ⟨reducedClass (X := X) (n := n + 1) z, rfl⟩⟩

lemma reducedHomologyEquiv_naturality (f : C(X, Y)) (a : ReducedHomology X (n + 1)) :
    reducedHomologyEquiv Y n (reducedMap f (n + 1) a) =
      singularHomologyMap (n + 1) f (reducedHomologyEquiv X n a) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  exact (singularHomologyMap_cycleClass f z (pushChain_mem_reducedCycles f z.2)).symm

/-- A one-simplex from a path. -/
def pathSimplex (γ : C(unitInterval, X)) : SingularSimplex X 1 :=
  γ.comp ⟨fun t ↦ ⟨t 1, stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩,
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩

lemma singularBoundary_pathSimplex (γ : C(unitInterval, X)) :
    singularBoundary X 0 (pathSimplex γ).toChain =
      SingularSimplex.toChain (ContinuousMap.const _ (γ 1) : SingularSimplex X 0) -
        SingularSimplex.toChain (ContinuousMap.const _ (γ 0) : SingularSimplex X 0) := by
  rw [singularBoundary_toChain, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_one_zsmul, sub_eq_add_neg]
  congr 1
  · refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t ↦ congrArg γ (Subtype.ext ?_))
    show stdSimplex.map (0 : Fin 2).succAbove t 1 = 1
    rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex]
    simp
  · refine congrArg Neg.neg
      (congrArg SingularSimplex.toChain (ContinuousMap.ext fun t ↦ congrArg γ (Subtype.ext ?_)))
    show stdSimplex.map (1 : Fin 2).succAbove t 1 = 0
    rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex]
    simp

lemma exists_boundary_eq_pushChain_sub {f g : C(X, Y)} (h : f.Homotopic g)
    (c : singularChains X 0) :
    ∃ w, singularBoundary Y 0 w = pushChain g 0 c - pushChain f 0 c := by
  obtain ⟨H⟩ := h
  refine chainsOf_le (H := (singularBoundary Y 0).range.comap (pushChain g 0 - pushChain f 0))
    (fun σ _ ↦ ?_) (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
  let p := σ (stdSimplex.vertex 0)
  refine ⟨(pathSimplex ⟨fun s ↦ H (s, p), by fun_prop⟩).toChain, ?_⟩
  rw [singularBoundary_pathSimplex, AddMonoidHom.sub_apply, pushChain_toChain, pushChain_toChain]
  congr 2
  · exact ContinuousMap.ext fun t ↦ (H.apply_one p).trans
      (congrArg (fun t ↦ g (σ t)) (Subsingleton.elim _ t))
  · exact ContinuousMap.ext fun t ↦ (H.apply_zero p).trans
      (congrArg (fun t ↦ f (σ t)) (Subsingleton.elim _ t))

/-- Homotopic maps induce the same map on reduced homology. -/
theorem reducedMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    reducedMap f n = reducedMap g n := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨z, rfl⟩ := reducedClass_surjective (X := X) a
  rcases n with _ | n
  · obtain ⟨w, hw⟩ := exists_boundary_eq_pushChain_sub h z.1
    exact (reducedClass_eq_of_sub_eq (a := reducedCyclesMap g 0 z)
      (b := reducedCyclesMap f 0 z) hw).symm
  · refine (reducedHomologyEquiv Y n).injective ?_
    rw [reducedHomologyEquiv_naturality, reducedHomologyEquiv_naturality]
    obtain ⟨H⟩ := h
    refine congrFun (congrArg DFunLike.coe ?_) _
    have e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom g) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℤ ℤ) (n + 1)
    simp only [singularHomologyMap]
    rw [e]

/-- Homotopic maps push a cycle to homologous cycles. -/
theorem exists_boundary_eq_sub_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g)
    {z : singularChains X (n + 1)}
    (hz : singularBoundary X n z = 0) :
    ∃ w, singularBoundary Y (n + 1) w = pushChain f (n + 1) z - pushChain g (n + 1) z := by
  have he := DFunLike.congr_fun (reducedMap_eq_of_homotopic (n := n + 1) h)
    (reducedClass (⟨z, hz⟩ : reducedCycles X (n + 1)))
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← sub_eq_zero, ← map_sub,
    reducedClass_eq_zero] at he
  exact he

/-- A homotopy equivalence induces an isomorphism on reduced homology. -/
def reducedEquivOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    ReducedHomology X n ≃+ ReducedHomology Y n :=
  { reducedMap e.toFun n with
    invFun := reducedMap e.invFun n
    left_inv := fun a ↦ by
      show reducedMap e.invFun n (reducedMap e.toFun n a) = a
      rw [← reducedMap_comp, reducedMap_eq_of_homotopic e.left_inv, reducedMap_id]
    right_inv := fun a ↦ by
      show reducedMap e.toFun n (reducedMap e.invFun n a) = a
      rw [← reducedMap_comp, reducedMap_eq_of_homotopic e.right_inv, reducedMap_id] }

lemma reducedMap_const (y : Y) (a : ReducedHomology X n) :
    reducedMap (ContinuousMap.const X y) n a = 0 := by
  rcases n with _ | n
  · obtain ⟨z, rfl⟩ := reducedClass_surjective a
    rw [reducedMap_reducedClass]
    let pt := SingularSimplex.toChain (ContinuousMap.const _ y : SingularSimplex Y 0)
    have key : ∀ c, pushChain (ContinuousMap.const X y) 0 c =
        zmultiplesHom (singularChains Y 0) pt (chainAugmentation X c) :=
      DFunLike.congr_fun (singularChains_addHom_ext (f := pushChain (ContinuousMap.const X y) 0)
        (g := (zmultiplesHom _ pt).comp (chainAugmentation X)) fun σ ↦ by
        simp only [pushChain_toChain, AddMonoidHom.comp_apply, chainAugmentation_toChain,
          zmultiplesHom_apply, one_zsmul]
        rfl)
    refine reducedClass_eq_zero.2 ⟨0, ?_⟩
    show _ = pushChain (ContinuousMap.const X y) 0 z.1
    rw [key, show chainAugmentation X z.1 = 0 from z.2, map_zero, map_zero]
  · have h1 : ContinuousMap.const X y =
        (ContinuousMap.const PUnit.{1} y).comp (ContinuousMap.const X PUnit.unit) := rfl
    have : Subsingleton (singularHomology (n + 1) PUnit.{1}) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) (n + 1)
          (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) n.succ_ne_zero)
    have : Subsingleton (ReducedHomology PUnit.{1} (n + 1)) :=
      (reducedHomologyEquiv PUnit n).injective.subsingleton
    rw [h1, reducedMap_comp,
      Subsingleton.elim (reducedMap (ContinuousMap.const X PUnit.unit) _ a) 0,
      map_zero]

/-- A contractible space has trivial reduced homology. -/
theorem subsingleton_reducedHomology_of_contractible [ContractibleSpace X] :
    Subsingleton (ReducedHomology X n) := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  rw [← reducedMap_id a, reducedMap_eq_of_homotopic hx, reducedMap_const]

section MayerVietoris

variable {U V : Set X}

lemma pushChain_subtypeInclusion_injective (A : Set X) :
    Function.Injective (pushChain (subtypeInclusion A) n) :=
  Function.LeftInverse.injective (chainRestriction_pushChain A)

lemma exists_pushChain_eq {A : Set X} {c : singularChains X n} (hc : c ∈ chainsWithin A n) :
    ∃ c' : singularChains A n, pushChain (subtypeInclusion A) n c' = c :=
  ⟨_, pushChain_chainRestriction hc⟩

lemma singularBoundary_pushChain_eq_iff {A : Set X} (w : singularChains A (n + 1))
    (c : singularChains A n) :
    singularBoundary X n (pushChain (subtypeInclusion A) (n + 1) w) =
      pushChain (subtypeInclusion A) n c ↔ singularBoundary A n w = c := by
  rw [← pushChain_singularBoundary]
  exact (pushChain_subtypeInclusion_injective A).eq_iff

lemma mem_reducedCycles_of_pushChain {A : Set X} {c : singularChains A n}
    (h : pushChain (subtypeInclusion A) n c ∈ reducedCycles X n) : c ∈ reducedCycles A n := by
  rcases n with _ | n
  · exact (chainAugmentation_pushChain (subtypeInclusion A) c).symm.trans h
  · show singularBoundary A n c = 0
    refine pushChain_subtypeInclusion_injective A ?_
    rw [pushChain_singularBoundary, map_zero]
    exact h

/-- `y` is a boundary piece of the cycle `z` for the cover by `U` and `V`: `z` is homologous to
`a + b` with `a` in `U` and `b` in `V`, and `y` is the boundary of `a`. -/
def IsConnectingPair (U V : Set X) (z : reducedCycles X (n + 1))
    (y : reducedCycles ↥(U ∩ V) n) : Prop :=
  ∃ a ∈ chainsWithin U (n + 1), ∃ b ∈ chainsWithin V (n + 1),
    (∃ w, singularBoundary X (n + 1) w = z.1 - (a + b)) ∧
      pushChain (subtypeInclusion (U ∩ V)) n y.1 = singularBoundary X n a

lemma isConnectingPair_add {z z' : reducedCycles X (n + 1)} {y y' : reducedCycles ↥(U ∩ V) n}
    (h : IsConnectingPair U V z y) (h' : IsConnectingPair U V z' y') :
    IsConnectingPair U V (z + z') (y + y') := by
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := h
  obtain ⟨a', ha', b', hb', ⟨w', hw'⟩, hy'⟩ := h'
  exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb',
    ⟨w + w', by rw [map_add, hw, hw']; simp only [AddSubgroup.coe_add]; abel⟩,
    by rw [AddSubgroup.coe_add, map_add, map_add, hy, hy']⟩

lemma isConnectingPair_neg {z : reducedCycles X (n + 1)} {y : reducedCycles ↥(U ∩ V) n}
    (h : IsConnectingPair U V z y) : IsConnectingPair U V (-z) (-y) := by
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := h
  exact ⟨-a, neg_mem ha, -b, neg_mem hb,
    ⟨-w, by rw [map_neg, hw]; simp only [NegMemClass.coe_neg]; abel⟩,
    by rw [NegMemClass.coe_neg, map_neg, map_neg, hy]⟩

omit [TopologicalSpace X] in
lemma bool_cover (hcover : U ∪ V = Set.univ) : ∀ x, ∃ i : Bool, x ∈ cond i U V := fun x ↦ by
  rcases hcover.symm.le (Set.mem_univ x) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

lemma bool_isOpen (hU : IsOpen U) (hV : IsOpen V) : ∀ i : Bool, IsOpen (cond i U V)
  | true => hU
  | false => hV

variable (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)

include hU hV hcover

lemma exists_isConnectingPair (z : reducedCycles X (n + 1)) :
    ∃ y, IsConnectingPair U V z y := by
  obtain ⟨w, hw⟩ := exists_smallChains_homologous (U := fun i : Bool ↦ cond i U V)
    (bool_isOpen hU hV) (bool_cover hcover) z.2
  obtain ⟨a, ha, b, hb, hab⟩ := mem_smallChains_pair hw
  have hd : singularBoundary X n a = -singularBoundary X n b := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, hab, map_sub, singularBoundary_boundary, sub_zero]
    exact z.2
  obtain ⟨y, hy⟩ :=
    exists_pushChain_eq (mem_chainsWithin_inter (singularBoundary_mem_chainsWithin ha)
    (hd ▸ neg_mem (singularBoundary_mem_chainsWithin hb)))
  exact ⟨⟨y, mem_reducedCycles_of_pushChain (hy ▸ singularBoundary_mem_reducedCycles a)⟩,
    a, ha, b, hb, ⟨w, by rw [hab]; abel⟩, hy⟩

lemma reducedClass_eq_zero_of_isConnectingPair {z : reducedCycles X (n + 1)}
    {y : reducedCycles ↥(U ∩ V) n} (h : IsConnectingPair U V z y) (hz : reducedClass z = 0) :
    reducedClass y = 0 := by
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := h
  obtain ⟨v, hv⟩ := reducedClass_eq_zero.1 hz
  obtain ⟨c, hc, hcab⟩ := exists_smallChains_boundary_eq (U := fun i : Bool ↦ cond i U V)
    (bool_isOpen hU hV) (bool_cover hcover) (z := a + b)
    (add_mem (chainsWithin_le_smallChains _ true ha) (chainsWithin_le_smallChains _ false hb))
    (c := v - w) (by rw [map_sub, hv, hw, sub_sub_cancel])
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hc
  rw [map_add] at hcab
  have hV' : a - singularBoundary X (n + 1) p ∈ chainsWithin V (n + 1) := by
    rw [show a - singularBoundary X (n + 1) p = singularBoundary X (n + 1) q - b by
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ (singularBoundary X (n + 1) p), hcab]]
    exact sub_mem (singularBoundary_mem_chainsWithin hq) hb
  obtain ⟨u, hu⟩ := exists_pushChain_eq
    (mem_chainsWithin_inter (sub_mem ha (singularBoundary_mem_chainsWithin hp)) hV')
  exact reducedClass_eq_zero.2 ⟨u, (singularBoundary_pushChain_eq_iff u y.1).1
    (by rw [hu, map_sub, singularBoundary_boundary, sub_zero, hy])⟩

/-- The connecting homomorphism of the Mayer–Vietoris sequence of an open cover by two sets. -/
def connectingMap (n : ℕ) : ReducedHomology X (n + 1) →+ ReducedHomology ↥(U ∩ V) n :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun z ↦ reducedClass (exists_isConnectingPair hU hV hcover z).choose)
      fun z z' ↦ by
        rw [← map_add, ← sub_eq_zero, ← map_sub]
        refine reducedClass_eq_zero_of_isConnectingPair hU hV hcover (z := z + z' + -(z + z')) ?_
          (by rw [add_neg_cancel, map_zero])
        rw [sub_eq_add_neg]
        exact isConnectingPair_add (exists_isConnectingPair hU hV hcover (z + z')).choose_spec
          (isConnectingPair_neg (isConnectingPair_add
            (exists_isConnectingPair hU hV hcover z).choose_spec
            (exists_isConnectingPair hU hV hcover z').choose_spec)))
    fun z hz ↦ reducedClass_eq_zero_of_isConnectingPair hU hV hcover
      (exists_isConnectingPair hU hV hcover z).choose_spec
      (reducedClass_eq_zero.2 (mem_reducedBoundaries.1 hz))

lemma connectingMap_reducedClass {z : reducedCycles X (n + 1)} {y : reducedCycles ↥(U ∩ V) n}
    (h : IsConnectingPair U V z y) :
    connectingMap hU hV hcover n (reducedClass z) = reducedClass y := by
  show reducedClass (exists_isConnectingPair hU hV hcover z).choose = reducedClass y
  rw [← sub_eq_zero, ← map_sub]
  refine reducedClass_eq_zero_of_isConnectingPair hU hV hcover (z := z + -z) ?_
    (by rw [add_neg_cancel, map_zero])
  rw [sub_eq_add_neg]
  exact isConnectingPair_add (exists_isConnectingPair hU hV hcover z).choose_spec
    (isConnectingPair_neg h)

/-- A class killed by the connecting map comes from the two open sets. -/
theorem exists_eq_add_of_connectingMap_eq_zero {x : ReducedHomology X (n + 1)}
    (hx : connectingMap hU hV hcover n x = 0) :
    ∃ (u : ReducedHomology U (n + 1)) (v : ReducedHomology V (n + 1)),
      reducedMap (subtypeInclusion U) _ u + reducedMap (subtypeInclusion V) _ v = x := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective x
  obtain ⟨y, hzy⟩ := exists_isConnectingPair hU hV hcover z
  rw [connectingMap_reducedClass hU hV hcover hzy] at hx
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := hzy
  obtain ⟨v, hv⟩ := reducedClass_eq_zero.1 hx
  have hv' := (singularBoundary_pushChain_eq_iff v y.1).2 hv
  rw [hy] at hv'
  set p := pushChain (subtypeInclusion (U ∩ V)) (n + 1) v with hp
  have hpI : p ∈ chainsWithin (U ∩ V) (n + 1) := pushChain_mem _ (fun x ↦ x.2) _
  obtain ⟨a', ha'⟩ := exists_pushChain_eq (sub_mem ha (chainsWithin_mono Set.inter_subset_left hpI))
  obtain ⟨b', hb'⟩ :=
    exists_pushChain_eq (add_mem hb (chainsWithin_mono Set.inter_subset_right hpI))
  have hz0 : singularBoundary X n a + singularBoundary X n b = 0 := by
    have := congrArg (singularBoundary X n) hw
    rw [singularBoundary_boundary, map_sub, show singularBoundary X n z.1 = 0 from z.2,
      zero_sub, eq_comm, neg_eq_zero, map_add] at this
    exact this
  have hA : a' ∈ reducedCycles U (n + 1) := mem_reducedCycles_of_pushChain (by
    show singularBoundary X n (pushChain (subtypeInclusion U) (n + 1) a') = 0
    rw [ha', map_sub, hv', sub_self])
  have hB : b' ∈ reducedCycles V (n + 1) := mem_reducedCycles_of_pushChain (by
    show singularBoundary X n (pushChain (subtypeInclusion V) (n + 1) b') = 0
    rw [hb', map_add, hv', add_comm, hz0])
  refine ⟨reducedClass ⟨a', hA⟩, reducedClass ⟨b', hB⟩, ?_⟩
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add]
  refine (reducedClass_eq_of_sub_eq (w := w) ?_).symm
  show singularBoundary X (n + 1) w =
    z.1 - (pushChain (subtypeInclusion U) (n + 1) a' + pushChain (subtypeInclusion V) (n + 1) b')
  rw [hw, ha', hb']
  abel

/-- The connecting map lands in the classes that die in both open sets. -/
theorem reducedMap_inclusion_connectingMap (x : ReducedHomology X (n + 1)) :
    reducedMap (ContinuousMap.inclusion Set.inter_subset_left) n (connectingMap hU hV hcover n x) =
        (0 : ReducedHomology U n) ∧
      reducedMap (ContinuousMap.inclusion Set.inter_subset_right) n
          (connectingMap hU hV hcover n x) = (0 : ReducedHomology V n) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective x
  obtain ⟨y, hzy⟩ := exists_isConnectingPair hU hV hcover z
  rw [connectingMap_reducedClass hU hV hcover hzy, reducedMap_reducedClass,
    reducedMap_reducedClass]
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := hzy
  obtain ⟨a', rfl⟩ := exists_pushChain_eq ha
  obtain ⟨b', rfl⟩ := exists_pushChain_eq hb
  have e₁ : pushChain (subtypeInclusion U) n
      (pushChain (ContinuousMap.inclusion (Set.inter_subset_left (t := V))) n y.1) =
        pushChain (subtypeInclusion (U ∩ V)) n y.1 := (pushChain_comp _ _ y.1).symm
  have e₂ : pushChain (subtypeInclusion V) n
      (pushChain (ContinuousMap.inclusion (Set.inter_subset_right (s := U))) n y.1) =
        pushChain (subtypeInclusion (U ∩ V)) n y.1 := (pushChain_comp _ _ y.1).symm
  refine ⟨reducedClass_eq_zero.2 ⟨a', pushChain_subtypeInclusion_injective U ?_⟩,
    reducedClass_eq_zero.2 ⟨-b', pushChain_subtypeInclusion_injective V ?_⟩⟩
  · rw [pushChain_singularBoundary, ← hy, ← e₁]
    rfl
  · have h0 := congrArg (singularBoundary X n) hw
    rw [singularBoundary_boundary, map_sub, show singularBoundary X n z.1 = 0 from z.2, zero_sub,
      eq_comm, neg_eq_zero, map_add, ← eq_neg_iff_add_eq_zero] at h0
    rw [pushChain_singularBoundary, map_neg, map_neg, ← h0, ← hy, ← e₂]
    rfl

/-- A class of the intersection that dies in both open sets is in the image of the connecting
map. -/
theorem exists_connectingMap_eq {y : ReducedHomology ↥(U ∩ V) n}
    (h₁ : reducedMap (ContinuousMap.inclusion Set.inter_subset_left) n
      y = (0 : ReducedHomology U n))
    (h₂ : reducedMap (ContinuousMap.inclusion Set.inter_subset_right) n y =
      (0 : ReducedHomology V n)) :
    ∃ x, connectingMap hU hV hcover n x = y := by
  obtain ⟨c, rfl⟩ := reducedClass_surjective y
  obtain ⟨a, ha⟩ := reducedClass_eq_zero.1 h₁
  obtain ⟨b, hb⟩ := reducedClass_eq_zero.1 h₂
  have ha' : singularBoundary X n (pushChain (subtypeInclusion U) (n + 1) a) =
      pushChain (subtypeInclusion (U ∩ V)) n c.1 := by
    rw [← pushChain_singularBoundary, ha]
    exact (pushChain_comp _ _ c.1).symm
  have hb' : singularBoundary X n (pushChain (subtypeInclusion V) (n + 1) b) =
      pushChain (subtypeInclusion (U ∩ V)) n c.1 := by
    rw [← pushChain_singularBoundary, hb]
    exact (pushChain_comp _ _ c.1).symm
  let z : reducedCycles X (n + 1) := ⟨pushChain (subtypeInclusion U) (n + 1) a +
    -pushChain (subtypeInclusion V) (n + 1) b, by
      show singularBoundary X n _ = 0
      rw [map_add, map_neg, ha', hb', add_neg_cancel]⟩
  refine ⟨reducedClass z, connectingMap_reducedClass hU hV hcover
    ⟨_, pushChain_mem (subtypeInclusion U) (fun x ↦ x.2) _, _,
      neg_mem (pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) _),
      ⟨0, by rw [map_zero, sub_self]⟩, ha'.symm⟩⟩

/-- Classes of the two open sets with sum zero come from one class of the intersection. -/
theorem exists_inter_of_add_eq_zero {u : ReducedHomology U n} {v : ReducedHomology V n}
    (h : reducedMap (subtypeInclusion U) n u + reducedMap (subtypeInclusion V) n v = 0) :
    ∃ y : ReducedHomology ↥(U ∩ V) n,
      reducedMap (ContinuousMap.inclusion Set.inter_subset_left) n y = u ∧
        reducedMap (ContinuousMap.inclusion Set.inter_subset_right) n y = -v := by
  obtain ⟨a, rfl⟩ := reducedClass_surjective u
  obtain ⟨b, rfl⟩ := reducedClass_surjective v
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add] at h
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 h
  replace hw : singularBoundary X n w =
      pushChain (subtypeInclusion U) n a.1 + pushChain (subtypeInclusion V) n b.1 := hw
  obtain ⟨c, hc, hcw⟩ := exists_smallChains_boundary_eq (U := fun i : Bool ↦ cond i U V)
    (bool_isOpen hU hV) (bool_cover hcover)
    (z := pushChain (subtypeInclusion U) n a.1 + pushChain (subtypeInclusion V) n b.1)
    (add_mem (chainsWithin_le_smallChains _ true (pushChain_mem (subtypeInclusion U) (fun x ↦
      x.2) _))
      (chainsWithin_le_smallChains _ false (pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) _))) hw
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hc
  rw [map_add] at hcw
  obtain ⟨p', rfl⟩ := exists_pushChain_eq hp
  obtain ⟨q', rfl⟩ := exists_pushChain_eq hq
  rw [← pushChain_singularBoundary, ← pushChain_singularBoundary] at hcw
  have hU' : pushChain (subtypeInclusion U) n (a.1 - singularBoundary U n p') =
      pushChain (subtypeInclusion V) n (singularBoundary V n q' - b.1) := by
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← hcw, add_comm]
  obtain ⟨d, hd⟩ := exists_pushChain_eq (A := U ∩ V) (mem_chainsWithin_inter
    (pushChain_mem (subtypeInclusion U) (fun x ↦ x.2) (a.1 - singularBoundary U n p'))
    (hU' ▸ pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) _))
  have hdl : pushChain (ContinuousMap.inclusion Set.inter_subset_left) n d =
      a.1 - singularBoundary U n p' :=
    pushChain_subtypeInclusion_injective U ((pushChain_comp _ _ d).symm.trans hd)
  have hdr : pushChain (ContinuousMap.inclusion Set.inter_subset_right) n d =
      singularBoundary V n q' - b.1 :=
    pushChain_subtypeInclusion_injective V ((pushChain_comp _ _ d).symm.trans (hd.trans hU'))
  have hdz : d ∈ reducedCycles ↥(U ∩ V) n := mem_reducedCycles_of_pushChain (hd ▸
    pushChain_mem_reducedCycles _ (sub_mem a.2 (singularBoundary_mem_reducedCycles p')))
  refine ⟨reducedClass ⟨d, hdz⟩, ?_, ?_⟩
  · rw [reducedMap_reducedClass]
    refine reducedClass_eq_of_sub_eq (w := -p') ?_
    show singularBoundary U n (-p') = pushChain _ n d - a.1
    rw [hdl, map_neg, sub_sub_cancel_left]
  · rw [reducedMap_reducedClass, ← map_neg]
    refine reducedClass_eq_of_sub_eq (w := q') ?_
    show singularBoundary V n q' = pushChain _ n d - -b.1
    rw [hdr, sub_neg_eq_add, sub_add_cancel]

/-- If both open sets have trivial reduced homology in the two degrees, the connecting map is an
isomorphism. -/
theorem connectingMap_bijective [Subsingleton (ReducedHomology U (n + 1))]
    [Subsingleton (ReducedHomology V (n + 1))] [Subsingleton (ReducedHomology U n)]
    [Subsingleton (ReducedHomology V n)] : Function.Bijective (connectingMap hU hV hcover n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦
    exists_connectingMap_eq hU hV hcover (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover hx
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]

end MayerVietoris

end Canon
