import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# First cohomology of a space relative to a subset

The first singular cohomology group of a pair `(X, s)`, with coefficients in an abelian group:
cocycles that vanish on the simplices lying in `s`, modulo the coboundaries of functions that
vanish on `s`. For `s` empty its elements give homomorphisms on first homology; for a set of base
points they also take values on paths between base points.

## Main definitions

* `Canon.RelativeCohomologyOne X s A`, with `RelativeCohomologyOne.map`.
* `Canon.RelativeCohomologyOne.pathValue`: the value on a path between points of `s`.
* `Canon.RelativeCohomologyOne.toHomologyHom`: the homomorphism on first homology.
* `Canon.RelativeCohomologyOne.connecting`: the connecting map from functions on `s`.
-/

noncomputable section

open CategoryTheory

namespace Canon

variable (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A]

/-- The coboundary of a cochain given on simplices: the alternating sum over the faces. -/
def singularCoboundary (n : ℕ) :
    (SingularSimplex X n → A) →+ (SingularSimplex X (n + 1) → A) where
  toFun f σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (σ.face i)
  map_zero' := funext fun σ ↦ by simp
  map_add' f g := funext fun σ ↦ by simp [smul_add, Finset.sum_add_distrib]

variable {X A} in
lemma evalChain_singularCoboundary {n : ℕ} (f : SingularSimplex X n → A)
    (c : singularChains X (n + 1)) :
    evalChain (singularCoboundary X A n f) c = evalChain f (singularBoundary X n c) :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := evalChain (singularCoboundary X A n f))
      (g := (evalChain f).comp (singularBoundary X n)) fun σ ↦ by
      simp [singularCoboundary, singularBoundary_toChain, map_sum, map_zsmul]) c

/-- The relative cochains: cochains that vanish on the simplices lying in `s`. -/
def relativeCochains (s : Set X) (n : ℕ) : AddSubgroup (SingularSimplex X n → A) where
  carrier := {f | ∀ σ : SingularSimplex X n, Set.range σ ⊆ s → f σ = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hf hg σ hσ ↦ by simp [hf σ hσ, hg σ hσ]
  neg_mem' := fun hf σ hσ ↦ by simp [hf σ hσ]

variable {X A} in
lemma mem_relativeCochains {s : Set X} {n : ℕ} {f : SingularSimplex X n → A} :
    f ∈ relativeCochains X A s n ↔ ∀ σ : SingularSimplex X n, Set.range σ ⊆ s → f σ = 0 :=
  Iff.rfl

/-- The relative 1-cocycles of the pair `(X, s)`. -/
def relativeCocycles (s : Set X) : AddSubgroup (SingularSimplex X 1 → A) :=
  relativeCochains X A s 1 ⊓ (singularCoboundary X A 1).ker

/-- The coboundaries of the relative 0-cochains. -/
def relativeCoboundaries (s : Set X) : AddSubgroup (SingularSimplex X 1 → A) :=
  (relativeCochains X A s 0).map (singularCoboundary X A 0)

/-- The first singular cohomology group `H¹(X, s; A)` of a space relative to a subset: 1-cochains
that vanish on the simplices in `s` and have coboundary zero, modulo the coboundaries of
0-cochains that vanish on `s`.


-/
abbrev RelativeCohomologyOne (s : Set X) : Type :=
  relativeCocycles X A s ⧸ (relativeCoboundaries X A s).addSubgroupOf (relativeCocycles X A s)

variable {X A}

namespace RelativeCohomologyOne

/-- The class of a relative cocycle. -/
def mk {s : Set X} : relativeCocycles X A s →+ RelativeCohomologyOne X A s :=
  QuotientAddGroup.mk' _

lemma mk_surjective {s : Set X} : Function.Surjective (mk (X := X) (A := A) (s := s)) :=
  QuotientAddGroup.mk'_surjective _

lemma mk_eq_zero {s : Set X} {f : relativeCocycles X A s} :
    mk f = 0 ↔ ∃ g ∈ relativeCochains X A s 0, singularCoboundary X A 0 g = f :=
  (QuotientAddGroup.eq_zero_iff f).trans AddSubgroup.mem_addSubgroupOf

/-- A cocycle takes equal values on chains that differ by a boundary. -/
lemma evalChain_boundary {s : Set X} (f : relativeCocycles X A s) (c : singularChains X 2) :
    evalChain (f : SingularSimplex X 1 → A) (singularBoundary X 1 c) = 0 := by
  rw [← evalChain_singularCoboundary, show singularCoboundary X A 1 f.1 = 0 from f.2.2]
  exact DFunLike.congr_fun
    (singularChains_addHom_ext (f := evalChain (0 : SingularSimplex X 2 → A)) (g := 0)
      fun σ ↦ by simp) c

/-! ### Functoriality -/

variable {Y : Type} [TopologicalSpace Y]

/-- Composition of simplices with a map, on cochains. -/
def cochainPullback (φ : C(X, Y)) (n : ℕ) :
    (SingularSimplex Y n → A) →+ (SingularSimplex X n → A) where
  toFun f σ := f (φ.comp σ)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cochainPullback_coboundary (φ : C(X, Y)) (n : ℕ) (f : SingularSimplex Y n → A) :
    cochainPullback φ (n + 1) (singularCoboundary Y A n f) =
      singularCoboundary X A n (cochainPullback φ n f) :=
  funext fun σ ↦ by simp [cochainPullback, singularCoboundary, SingularSimplex.face,
    ContinuousMap.comp_assoc]

variable {s : Set X} {t : Set Y}

lemma cochainPullback_mem {φ : C(X, Y)} (h : Set.MapsTo φ s t) {n : ℕ}
    {f : SingularSimplex Y n → A} (hf : f ∈ relativeCochains Y A t n) :
    cochainPullback φ n f ∈ relativeCochains X A s n :=
  fun σ hσ ↦ hf _ (by rintro _ ⟨u, rfl⟩; exact h (hσ ⟨u, rfl⟩))

lemma cochainPullback_mem_cocycles {φ : C(X, Y)} (h : Set.MapsTo φ s t)
    (f : relativeCocycles Y A t) : cochainPullback φ 1 f.1 ∈ relativeCocycles X A s :=
  AddSubgroup.mem_inf.2 ⟨cochainPullback_mem h f.2.1, show singularCoboundary X A 1 _ = 0 by
    rw [← cochainPullback_coboundary, show singularCoboundary Y A 1 f.1 = 0 from f.2.2, map_zero]⟩

lemma cochainPullback_mem_coboundaries {φ : C(X, Y)} (h : Set.MapsTo φ s t)
    {f : SingularSimplex Y 1 → A} (hf : f ∈ relativeCoboundaries Y A t) :
    cochainPullback φ 1 f ∈ relativeCoboundaries X A s := by
  obtain ⟨g, hg, hgf⟩ := hf
  exact AddSubgroup.mem_map.2 ⟨cochainPullback φ 0 g, cochainPullback_mem h hg,
    (cochainPullback_coboundary φ 0 g).symm.trans (congrArg (cochainPullback φ 1) hgf)⟩

/-- The homomorphism induced by a map of pairs, in the direction opposite to the map.

-/
def map (φ : C(X, Y)) (h : Set.MapsTo φ s t) :
    RelativeCohomologyOne Y A t →+ RelativeCohomologyOne X A s :=
  QuotientAddGroup.map _ _
    (((cochainPullback φ 1).comp (relativeCocycles Y A t).subtype).codRestrict _
      (cochainPullback_mem_cocycles h))
    fun _ hf ↦ AddSubgroup.mem_comap.2 (AddSubgroup.mem_addSubgroupOf.2
      (cochainPullback_mem_coboundaries h (AddSubgroup.mem_addSubgroupOf.1 hf)))

@[simp]
lemma map_mk (φ : C(X, Y)) (h : Set.MapsTo φ s t) (f : relativeCocycles Y A t) :
    map φ h (mk f) = mk ⟨cochainPullback φ 1 f.1, cochainPullback_mem_cocycles h f⟩ :=
  rfl

@[simp]
lemma map_id (c : RelativeCohomologyOne X A s) :
    map (ContinuousMap.id X) (Set.mapsTo_id s) c = c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  rfl

lemma map_map {Z : Type} [TopologicalSpace Z] {u : Set Z} (φ : C(X, Y)) (h : Set.MapsTo φ s t)
    (ψ : C(Y, Z)) (h' : Set.MapsTo ψ t u) (c : RelativeCohomologyOne Z A u) :
    map φ h (map ψ h' c) = map (ψ.comp φ) (h'.comp h) c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  rfl

/-! ### Values on paths and on homology -/

/-- A relative coboundary vanishes on paths between points of `s`. -/
lemma coboundary_pathSimplex_eq_zero {p q : X} (γ : Path p q) (hp : p ∈ s) (hq : q ∈ s)
    {f : SingularSimplex X 1 → A} (hf : f ∈ relativeCoboundaries X A s) :
    f (Hurewicz.pathSimplex γ) = 0 := by
  obtain ⟨g, hg, rfl⟩ := hf
  have key : ∀ i : Fin 2,
      g (SingularSimplex.face (n := 0) (Hurewicz.pathSimplex γ) i) = 0 := fun i ↦
    mem_relativeCochains.1 hg _ (by
      rintro _ ⟨u, rfl⟩
      change stdSimplex ℝ (Fin 1) at u
      rw [show u = stdSimplex.vertex 0 from @Subsingleton.elim _ _ _ _]
      have h0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (0 : Fin 2)) = 0 :=
        Subtype.ext (by simp)
      have h1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (1 : Fin 2)) = 1 :=
        Subtype.ext (by simp)
      fin_cases i <;>
        simp [SingularSimplex.face, Hurewicz.pathSimplex, stdSimplex.map_vertex, h0, h1, hp, hq])
  simp [singularCoboundary, key]

/-- The value of a class on a path between two points of `s`, or on a loop based in `s`: the
value of a cocycle on the path as a 1-simplex.

-/
def pathValue {p q : X} (γ : Path p q) (hp : p ∈ s) (hq : q ∈ s) :
    RelativeCohomologyOne X A s →+ A :=
  QuotientAddGroup.lift _
    ((Pi.evalAddMonoidHom (fun _ ↦ A) (Hurewicz.pathSimplex γ)).comp
      (relativeCocycles X A s).subtype)
    fun _ hf ↦ coboundary_pathSimplex_eq_zero γ hp hq (AddSubgroup.mem_addSubgroupOf.1 hf)

@[simp]
lemma pathValue_mk {p q : X} (γ : Path p q) (hp : p ∈ s) (hq : q ∈ s)
    (f : relativeCocycles X A s) : pathValue γ hp hq (mk f) = f.1 (Hurewicz.pathSimplex γ) :=
  rfl

/-- The value of a cocycle on cycles. -/
def cycleValue (f : relativeCocycles X A s) : singularCycles X 0 →+ A :=
  (evalChain (f : SingularSimplex X 1 → A)).comp (singularCycles X 0).subtype

lemma cycleValue_eq_zero (f : relativeCocycles X A s) :
    (cycleClass X 0).ker ≤ (cycleValue f).ker := fun z hz ↦ by
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff z).1 hz
  show evalChain (f : SingularSimplex X 1 → A) z.1 = 0
  rw [← hw, evalChain_boundary]

/-- The value of a cocycle on homology classes. -/
def classValue (f : relativeCocycles X A s) : singularHomology 1 X →+ A :=
  (cycleClass X 0).liftOfSurjective cycleClass_surjective ⟨cycleValue f, cycleValue_eq_zero f⟩

lemma classValue_cycleClass (f : relativeCocycles X A s) (z : singularCycles X 0) :
    classValue f (cycleClass X 0 z) = evalChain (f : SingularSimplex X 1 → A) z.1 :=
  AddMonoidHom.liftOfRightInverse_comp_apply (cycleClass X 0) _
    (Function.rightInverse_surjInv cycleClass_surjective) _ z

lemma evalChain_add (f g : SingularSimplex X 1 → A) (c : singularChains X 1) :
    evalChain (f + g) c = evalChain f c + evalChain g c :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := evalChain (f + g)) (g := evalChain f + evalChain g)
      fun σ ↦ by simp) c

/-- A relative coboundary has value zero on homology. -/
lemma classValue_coboundary (f : relativeCocycles X A s)
    (hf : f.1 ∈ relativeCoboundaries X A s) : classValue f = 0 := by
  obtain ⟨g, -, hgf⟩ := hf
  refine AddMonoidHom.ext fun h ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective h
  rw [classValue_cycleClass, ← hgf, evalChain_singularCoboundary,
    show singularBoundary X 0 z.1 = 0 from z.2, map_zero]
  rfl

/-- The homomorphism on first homology given by a class: the value of a cocycle on cycles. It
forgets the values on paths between points of `s`.

-/
def toHomologyHom : RelativeCohomologyOne X A s →+ (singularHomology 1 X →+ A) :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' classValue fun f g ↦ AddMonoidHom.ext fun h ↦ by
      obtain ⟨z, rfl⟩ := cycleClass_surjective h
      simp [classValue_cycleClass, evalChain_add])
    fun f hf ↦ classValue_coboundary f (AddSubgroup.mem_addSubgroupOf.1 hf)

@[simp]
lemma toHomologyHom_cycleClass (f : relativeCocycles X A s) (z : singularCycles X 0) :
    toHomologyHom (mk f) (cycleClass X 0 z) = evalChain (f : SingularSimplex X 1 → A) z.1 :=
  classValue_cycleClass f z

/-- The value on a path of a pulled back class is the value on the image path. -/
@[simp]
lemma pathValue_map (φ : C(X, Y)) (h : Set.MapsTo φ s t) {p q : X} (γ : Path p q) (hp : p ∈ s)
    (hq : q ∈ s) (c : RelativeCohomologyOne Y A t) :
    pathValue γ hp hq (map φ h c) = pathValue (γ.map φ.continuous) (h hp) (h hq) c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  rfl

/-- The values of a class add up under concatenation of paths. -/
lemma pathValue_trans {p q u : X} (γ : Path p q) (δ : Path q u) (hp : p ∈ s) (hq : q ∈ s)
    (hu : u ∈ s) (c : RelativeCohomologyOne X A s) :
    pathValue (γ.trans δ) hp hu c = pathValue γ hp hq c + pathValue δ hq hu c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  have h : (singularChainComplex X).pOpcycles 1
      (SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex (γ.trans δ)) -
        SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex γ) -
        SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex δ)) = 0 := by
    rw [map_sub, map_sub, sub_sub, sub_eq_zero]
    exact Hurewicz.pathClass_trans γ δ
  have key : ∀ z : singularChains X 1, (singularChainComplex X).pOpcycles 1 z = 0 →
      ∃ w, singularBoundary X 1 w = z := fun z hz ↦ by
    have key' : ∀ j, j = 2 → (∃ w, (singularChainComplex X).d j 1 w = z) →
        ∃ w, singularBoundary X 1 w = z := by
      rintro j rfl ⟨w, hw⟩
      exact ⟨w, hw⟩
    exact key' _ (ChainComplex.prev ℕ 1)
      ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff ((singularChainComplex X).sc 1) z).1 hz)
  obtain ⟨w, hw⟩ := key _ h
  have h0 := evalChain_boundary f w
  rw [hw, map_sub, map_sub, evalChain_toChain, evalChain_toChain, evalChain_toChain, sub_sub,
    sub_eq_zero] at h0
  exact h0

/-- The value on homology of a pulled back class is the value on the image class. -/
lemma toHomologyHom_map (φ : C(X, Y)) (h : Set.MapsTo φ s t) (c : RelativeCohomologyOne Y A t)
    (a : singularHomology 1 X) :
    toHomologyHom (map φ h c) a = toHomologyHom c (singularHomologyMap 1 φ a) := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  obtain ⟨z, rfl⟩ := cycleClass_surjective a
  have hz : pushChain φ 1 z.1 ∈ singularCycles Y 0 := by
    show singularBoundary Y 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary X 0 z.1 = 0 from z.2, map_zero]
  rw [singularHomologyMap_cycleClass φ z hz, map_mk, toHomologyHom_cycleClass,
    toHomologyHom_cycleClass]
  refine DFunLike.congr_fun (singularChains_addHom_ext (g := (evalChain f.1).comp (pushChain φ 1))
    fun σ ↦ ?_) z.1
  simp [cochainPullback]

/-! ### The connecting map -/

open scoped Classical in
/-- A function on `s` as a 0-cochain, zero off `s`. -/
def extendCochain : LocallyConstant s A →+ (SingularSimplex X 0 → A) where
  toFun φ σ := if h : σ (stdSimplex.vertex 0) ∈ s then φ ⟨_, h⟩ else 0
  map_zero' := funext fun σ ↦ by simp
  map_add' φ ψ := funext fun σ ↦ by by_cases h : σ (stdSimplex.vertex 0) ∈ s <;> simp [h]

lemma coboundary_extendCochain_mem (φ : LocallyConstant s A) :
    singularCoboundary X A 0 (extendCochain φ) ∈ relativeCocycles X A s := by
  constructor
  · refine mem_relativeCochains.2 fun σ hσ ↦ ?_
    let σ' : C(stdSimplex ℝ (Fin 2), s) := ⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, by fun_prop⟩
    have h := (φ.isLocallyConstant.comp_continuous σ'.continuous).apply_eq_of_preconnectedSpace
      (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    have hm : ∀ v, σ v ∈ s := fun v ↦ hσ ⟨v, rfl⟩
    simp [singularCoboundary, extendCochain, SingularSimplex.face, stdSimplex.map_vertex,
      Fin.sum_univ_two, hm]
    exact (add_neg_eq_zero.2 h)
  · refine funext fun σ ↦ ?_
    show singularCoboundary X A 1 (singularCoboundary X A 0 _) σ = 0
    have h := evalChain_singularCoboundary (singularCoboundary X A 0 (extendCochain φ)) σ.toChain
    rw [evalChain_toChain, evalChain_singularCoboundary, singularBoundary_boundary, map_zero] at h
    exact h

/-- The connecting map from the locally constant functions on `s`, all functions for a finite set
of base points in a Hausdorff space: a function goes to the class of the coboundary of an extension
of it. Its value on a path between points of `s` is the increment of the function from start to
end.


-/
def connecting : LocallyConstant s A →+ RelativeCohomologyOne X A s :=
  mk.comp (((singularCoboundary X A 0).comp extendCochain).codRestrict _
    coboundary_extendCochain_mem)

/-! ### Disjoint unions -/

variable {n : ℕ}

open scoped Classical in
/-- The cochains on a disjoint union given by cochains on the two parts, as every simplex lies in
one part. -/
def sumCochain (n : ℕ) (f : SingularSimplex X n → A) (g : SingularSimplex Y n → A) :
    SingularSimplex (X ⊕ Y) n → A := fun σ ↦
  match σ (stdSimplex.vertex 0) with
  | Sum.inl x => f ((⟨Sum.elim id (fun _ ↦ x), by fun_prop⟩ : C(X ⊕ Y, X)).comp σ)
  | Sum.inr y => g ((⟨Sum.elim (fun _ ↦ y) id, by fun_prop⟩ : C(X ⊕ Y, Y)).comp σ)

lemma exists_comp_eq (σ : SingularSimplex (X ⊕ Y) n) :
    (∃ τ : SingularSimplex X n, (⟨Sum.inl, by fun_prop⟩ : C(X, X ⊕ Y)).comp τ = σ) ∨
      ∃ τ : SingularSimplex Y n, (⟨Sum.inr, by fun_prop⟩ : C(Y, X ⊕ Y)).comp τ = σ := by
  have hpre : IsPreconnected (Set.range σ) := isPreconnected_range σ.continuous
  have hclopen : IsClopen (Set.range (Sum.inl : X → X ⊕ Y)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases em (Set.range σ ∩ Set.range (Sum.inl : X → X ⊕ Y)).Nonempty with h | h
  · left
    have hex : ∀ t, ∃ x, Sum.inl x = σ t := fun t ↦ hpre.subset_isClopen hclopen h ⟨t, rfl⟩
    choose τ hτ using hex
    refine ⟨⟨τ, ?_⟩, ContinuousMap.ext hτ⟩
    rw [(Topology.IsEmbedding.inl : Topology.IsEmbedding (Sum.inl : X → X ⊕ Y)).continuous_iff]
    exact σ.continuous.congr fun t ↦ (hτ t).symm
  · right
    have hex : ∀ t, ∃ y, Sum.inr y = σ t := fun t ↦ by
      cases hσ : σ t with
      | inl x => exact absurd ⟨σ t, ⟨t, rfl⟩, x, hσ.symm⟩ h
      | inr y => exact ⟨y, rfl⟩
    choose τ hτ using hex
    refine ⟨⟨τ, ?_⟩, ContinuousMap.ext hτ⟩
    rw [(Topology.IsEmbedding.inr : Topology.IsEmbedding (Sum.inr : Y → X ⊕ Y)).continuous_iff]
    exact σ.continuous.congr fun t ↦ (hτ t).symm

omit [AddCommGroup A] in
lemma sumCochain_inl (f : SingularSimplex X n → A) (g : SingularSimplex Y n → A)
    (τ : SingularSimplex X n) :
    sumCochain n f g ((⟨Sum.inl, by fun_prop⟩ : C(X, X ⊕ Y)).comp τ) = f τ :=
  congrArg f (ContinuousMap.ext fun _ ↦ rfl)

omit [AddCommGroup A] in
lemma sumCochain_inr (f : SingularSimplex X n → A) (g : SingularSimplex Y n → A)
    (τ : SingularSimplex Y n) :
    sumCochain n f g ((⟨Sum.inr, by fun_prop⟩ : C(Y, X ⊕ Y)).comp τ) = g τ :=
  congrArg g (ContinuousMap.ext fun _ ↦ rfl)

lemma coboundary_sumCochain (f : SingularSimplex X n → A) (g : SingularSimplex Y n → A) :
    singularCoboundary (X ⊕ Y) A n (sumCochain n f g) =
      sumCochain (n + 1) (singularCoboundary X A n f) (singularCoboundary Y A n g) := by
  funext σ
  rcases exists_comp_eq σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · rw [sumCochain_inl]
    simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, SingularSimplex.face,
      ContinuousMap.comp_assoc, sumCochain_inl]
  · rw [sumCochain_inr]
    simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, SingularSimplex.face,
      ContinuousMap.comp_assoc, sumCochain_inr]

lemma sumCochain_mem {f : SingularSimplex X n → A} {g : SingularSimplex Y n → A}
    (hf : f ∈ relativeCochains X A s n) (hg : g ∈ relativeCochains Y A t n) :
    sumCochain n f g ∈ relativeCochains (X ⊕ Y) A (Sum.elim (· ∈ s) (· ∈ t)) n := by
  refine mem_relativeCochains.2 fun σ hσ ↦ ?_
  rcases exists_comp_eq σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · rw [sumCochain_inl]
    exact mem_relativeCochains.1 hf τ (by rintro _ ⟨u, rfl⟩; exact hσ ⟨u, rfl⟩)
  · rw [sumCochain_inr]
    exact mem_relativeCochains.1 hg τ (by rintro _ ⟨u, rfl⟩; exact hσ ⟨u, rfl⟩)

lemma sumCochain_mem_cocycles (f : relativeCocycles X A s) (g : relativeCocycles Y A t) :
    sumCochain 1 f.1 g.1 ∈ relativeCocycles (X ⊕ Y) A (Sum.elim (· ∈ s) (· ∈ t)) := by
  refine AddSubgroup.mem_inf.2 ⟨sumCochain_mem f.2.1 g.2.1, AddMonoidHom.mem_ker.2 ?_⟩
  rw [coboundary_sumCochain, show singularCoboundary X A 1 f.1 = 0 from f.2.2,
    show singularCoboundary Y A 1 g.1 = 0 from g.2.2]
  funext σ
  rcases exists_comp_eq σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · rw [sumCochain_inl]; rfl
  · rw [sumCochain_inr]; rfl

/-- Cochains on the parts that differ by relative coboundaries give such cochains on the union. -/
lemma sumCochain_sub_mem {f f' : SingularSimplex X 1 → A} {g g' : SingularSimplex Y 1 → A}
    (hf : -f + f' ∈ relativeCoboundaries X A s) (hg : -g + g' ∈ relativeCoboundaries Y A t) :
    -sumCochain 1 f g + sumCochain 1 f' g' ∈
      relativeCoboundaries (X ⊕ Y) A (Sum.elim (· ∈ s) (· ∈ t)) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  refine AddSubgroup.mem_map.2 ⟨sumCochain 0 a b, sumCochain_mem ha hb, ?_⟩
  rw [coboundary_sumCochain, ha', hb']
  funext σ
  rcases exists_comp_eq σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · simp [sumCochain_inl]
  · simp [sumCochain_inr]

/-- The class on a disjoint union that restricts to given classes on the two parts.

-/
def sum : RelativeCohomologyOne X A s → RelativeCohomologyOne Y A t →
    RelativeCohomologyOne (X ⊕ Y) A (Sum.elim (· ∈ s) (· ∈ t)) :=
  Quotient.map₂ (fun f g ↦ ⟨sumCochain 1 f.1 g.1, sumCochain_mem_cocycles f g⟩)
    fun _ _ hf _ _ hg ↦ QuotientAddGroup.leftRel_apply.2 (AddSubgroup.mem_addSubgroupOf.2
      (sumCochain_sub_mem (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.leftRel_apply.1 hf))
        (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.leftRel_apply.1 hg))))

/-- The class on a disjoint union restricts to the class of the first part. -/
lemma map_inl_sum (c : RelativeCohomologyOne X A s) (d : RelativeCohomologyOne Y A t) :
    map ⟨Sum.inl, by fun_prop⟩ (fun _ h ↦ h) (sum c d) = c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  obtain ⟨g, rfl⟩ := mk_surjective d
  exact congrArg mk (Subtype.ext (funext (sumCochain_inl f.1 g.1)))

/-- The class on a disjoint union restricts to the class of the second part. -/
lemma map_inr_sum (c : RelativeCohomologyOne X A s) (d : RelativeCohomologyOne Y A t) :
    map ⟨Sum.inr, by fun_prop⟩ (fun _ h ↦ h) (sum c d) = d := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  obtain ⟨g, rfl⟩ := mk_surjective d
  exact congrArg mk (Subtype.ext (funext (sumCochain_inr f.1 g.1)))

end RelativeCohomologyOne

end Canon
