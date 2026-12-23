import Canon.Topology.Category.CompactlyGenerated.Closed
import Mathlib.Analysis.Real.Cardinality

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology

namespace KTop.Sanity

/-- `t ↦ t` is continuous into `Iobj`: its topology is no finer than the usual one; equality is
`mapIobjHomeo`. -/
theorem continuous_up_Iobj : Continuous (fun t : unitInterval ↦ (ULift.up t : Iobj.{u})) :=
  continuous_uliftUp

/-- The pin of `d¹ = ev₀` on the bare definition: `endpoint 0` is the point `0` of `|Δ¹|`. -/
theorem endpoint_zero_apply : ap (endpoint.{u} 0) PUnit.unit = ULift.up 0 := rfl

/-- The other endpoint: `endpoint 1` is the point `1` of `|Δ¹|`. -/
theorem endpoint_one_apply : ap (endpoint.{u} 1) PUnit.unit = ULift.up 1 := rfl

/-- The k-product of `kTop` is the concrete `k(A × B)`, by `rfl`. -/
theorem tensorObj_eq_pr (A B : KTop.{u}) : A ⊗ B = Pr A B := rfl

/-- The pairing sends `t` to the point `(f t, g t)` of `k(A × B)`. -/
theorem lift_apply {T A B : KTop.{u}} (f : T ⟶ A) (g : T ⟶ B) (t : T) :
    ap (lift f g) t = ofP (ap f t) (ap g t) := rfl

/-- The equivalence with `CompactlyGenerated.{u, u}` does not change the underlying space. -/
theorem equivCompactlyGenerated_functor_obj (X : KTop.{u}) :
    (equivCompactlyGenerated.functor.obj X).toTop = X.obj := rfl

/-- The inverse equivalence does not change the underlying space either. -/
theorem equivCompactlyGenerated_inverse_obj (X : CompactlyGenerated.{u, u}) :
    (equivCompactlyGenerated.inverse.obj X).obj = X.toTop := rfl

/-- The unit interval of Mathlib is a k-space in the library's sense, through the bridge. -/
theorem uCompactlyGenerated_interval : UCompactlyGeneratedSpace.{u} (ULift.{u} unitInterval) :=
  (isGeneratedBy_iff _).1 inferInstance

/-- Evaluation at `t`, the transpose of `endpoint t ≫ cotensorCounit`, sends `v` to `v t`. -/
theorem pathEval_apply (Y : KTop.{u}) (t : unitInterval) (v : (ihom Iobj.{u}).obj Y) :
    ap ((eHomEquiv KTop.{u}).symm (endpoint t ≫ cotensorCounit Iobj Y)) v =
      fnI v (ULift.up t) := by
  change ap (MonoidalClosed.uncurry' (endpoint t ≫ cotensorCounit Iobj Y)) v = _
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_eq]
  exact cotensorCounit_apply Iobj Y _ v

/-- The pointwise pin of `p₀`: evaluation at the endpoint `0` sends a path to its start. -/
theorem pathEval_zero_apply (Y : KTop.{u}) (v : (ihom Iobj.{u}).obj Y) :
    ap ((eHomEquiv KTop.{u}).symm (endpoint 0 ≫ cotensorCounit Iobj Y)) v = fnI v (ULift.up 0) :=
  pathEval_apply Y 0 v

/-- The identity path of `|Δ¹|`, as a point of `Map(|Δ¹|, |Δ¹|)`. -/
def idPath : (ihom Iobj.{u}).obj Iobj :=
  ap (MonoidalClosed.curry (fst Iobj (𝟙_ KTop.{u}))) PUnit.unit

/-- The identity path sends `t` to `t`. -/
theorem fnI_idPath (t : Iobj.{u}) : fnI idPath.{u} t = t := by
  rw [idPath, curry_eq]
  rfl

/-- `0 ≠ 1`: evaluation at the endpoint `0` and at the endpoint `1` are different maps. -/
theorem pathEval_zero_ne_one :
    (eHomEquiv KTop.{u} (X := (ihom Iobj.{u}).obj Iobj) (Y := Iobj)).symm
        (endpoint 0 ≫ cotensorCounit Iobj Iobj) ≠
      (eHomEquiv KTop.{u} (X := (ihom Iobj.{u}).obj Iobj) (Y := Iobj)).symm
        (endpoint 1 ≫ cotensorCounit Iobj Iobj) := fun h ↦ by
  have h' := congrArg (fun g ↦ ap g idPath.{u}) h
  beta_reduce at h'
  rw [pathEval_apply, pathEval_apply, fnI_idPath, fnI_idPath] at h'
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val (congrArg ULift.down h'))

/-- The k-continuous paths in `Y`, with the topology of `Map`, are the continuous paths with the
compact-open topology (`|Δ¹|` is itself a test space). -/
def mapIobjHomeo (Y : KTop.{u}) :
    ContinuousMapGeneratedBy KTest.{u} Iobj.{u} Y ≃ₜ C(ULift.{u} unitInterval, Y) where
  toFun g := ⟨g, (IsGeneratedBy.continuous_iff KTest.{u} _).2 g.prop⟩
  invFun g := ⟨g, g.continuous.continuousGeneratedBy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ContinuousMapGeneratedBy.continuous_precomp (X := KTest.{u})
    (i := CompHaus.of (ULift.{u} unitInterval)) (ContinuousMap.id _)
  continuous_invFun := ContinuousMapGeneratedBy.continuous_iff.2 fun _ f ↦
    ContinuousMap.continuous_precomp f

/-- Row (v): `Map(|Δ¹|, Y) ≅ k C(I, Y)`, `C(I, Y)` with the compact-open topology. -/
def mapIobjIso (Y : KTop.{u}) : Map Iobj.{u} Y ≅ kify C(ULift.{u} unitInterval, Y) where
  hom := mk (fun v ↦ toK (mapIobjHomeo Y (fromK v)))
    (continuous_toK_comp _ ((mapIobjHomeo Y).continuous.comp
      WithGeneratedByTopology.continuous_equiv))
  inv := mk (fun v ↦ toK ((mapIobjHomeo Y).symm (fromK v)))
    (continuous_toK_comp _ ((mapIobjHomeo Y).symm.continuous.comp
      WithGeneratedByTopology.continuous_equiv))
  hom_inv_id := hom_ext' fun _ ↦ rfl
  inv_hom_id := hom_ext' fun _ ↦ rfl

/-- The iso of row (v) does not change the path. -/
theorem mapIobjIso_apply (Y : KTop.{u}) (v : Map Iobj.{u} Y) (t : ULift.{u} unitInterval) :
    fromK (T := C(ULift.{u} unitInterval, Y)) (ap (mapIobjIso Y).hom v) t = fn v t := rfl

/-- The empty space is a k-space. -/
instance isGeneratedBy_pempty : IsGeneratedBy KTest.{u} PEmpty.{u + 1} :=
  ⟨continuous_of_discreteTopology⟩

/-- The empty k-space. -/
abbrev E : KTop.{u} := GeneratedByTopCat.of PEmpty.{u + 1}

/-- `∅ ⊗ B` is empty. -/
theorem isEmpty_empty_tensor (B : KTop.{u}) : IsEmpty ((E ⊗ B : KTop.{u}) : Type u) :=
  ⟨fun z ↦ isEmptyElim (ap (fst E B) z)⟩

/-- The cotensor by `∅`: `Map(∅, X)` has at most one point. -/
theorem subsingleton_ihom_empty (X : KTop.{u}) : Subsingleton ((ihom E).obj X : Type u) :=
  ⟨fun _ _ ↦ ihomI_ext fun a ↦ isEmptyElim a⟩

/-- The cotensor by `∅`: `Map(∅, X)` has a point (the empty map). -/
theorem nonempty_ihom_empty (X : KTop.{u}) : Nonempty ((ihom E).obj X : Type u) :=
  ⟨ap (MonoidalClosed.curry (fst E Pt ≫ (mk (fun z ↦ isEmptyElim z)
    continuous_of_discreteTopology : E ⟶ X))) PUnit.unit⟩

/-- `Map(A, pt)` has at most one point. -/
theorem subsingleton_ihom_pt (A : KTop.{u}) : Subsingleton ((ihom A).obj Pt : Type u) :=
  ⟨fun _ _ ↦ ihomI_ext fun _ ↦ rfl⟩

section Kify

variable (T : Type u) [TopologicalSpace T]

/-- The closed sets of `kX` are exactly the compactly closed subsets of `X`: those whose preimage
under every continuous map from a compact Hausdorff space to `X` is closed. -/
theorem isClosed_kify_iff (A : Set (kify T)) :
    IsClosed A ↔ ∀ (K : CompHaus.{u}) (f : C(K, T)), IsClosed ((fun k ↦ toK (f k)) ⁻¹' A) := by
  change IsClosed (fromK (T := T) ⁻¹' (toK (T := T) ⁻¹' A)) ↔ _
  rw [WithGeneratedByTopology.isClosed_iff]
  exact ⟨fun h K f ↦ h f, fun h K f ↦ h K f⟩

/-- The open sets of `kX` are the subsets of `X` whose preimage under every continuous map from a
compact Hausdorff space to `X` is open. -/
theorem isOpen_kify_iff (A : Set (kify T)) :
    IsOpen A ↔ ∀ (K : CompHaus.{u}) (f : C(K, T)), IsOpen ((fun k ↦ toK (f k)) ⁻¹' A) := by
  change IsOpen (fromK (T := T) ⁻¹' (toK (T := T) ⁻¹' A)) ↔ _
  rw [WithGeneratedByTopology.isOpen_iff]
  exact ⟨fun h K f ↦ h f, fun h K f ↦ h K f⟩

/-- The counit: the identity function `kX → X` is continuous. -/
def kifyCounit : C(kify T, T) :=
  ⟨fromK, WithGeneratedByTopology.continuous_equiv⟩

/-- The counit `kX → X` is the identity function. -/
theorem kifyCounit_apply (x : kify T) : kifyCounit T x = fromK x :=
  rfl

/-- The counit `kX → X` is a bijection. -/
theorem bijective_kifyCounit : Function.Bijective (kifyCounit T) :=
  (WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := T)).bijective

/-- Every continuous map from a compact Hausdorff space into `X` is continuous into `kX`. -/
def liftCompHaus (K : CompHaus.{u}) (f : C(K, T)) : C(K, kify T) :=
  ⟨fun k ↦ toK (f k), continuous_def.2 fun U hU ↦ (isOpen_kify_iff T U).1 hU K f⟩

/-- Every continuous map from a compact Hausdorff space into `X` factors through the counit
`kX → X`. -/
theorem kifyCounit_liftCompHaus (K : CompHaus.{u}) (f : C(K, T)) (k : K) :
    kifyCounit T (liftCompHaus T K f k) = f k :=
  rfl

/-- The topology of `kX` is the finest topology on the set `X` through which every continuous map
from a compact Hausdorff space to `X` factors: if `Z` is the set `X` with another such topology,
`e : Z ≃ X` being the identification, then the identity function `kX → Z` is continuous. By
`liftCompHaus` the topology of `kX` is itself such a topology. -/
theorem continuous_symm_comp_fromK {Z : Type u} [TopologicalSpace Z] (e : Z ≃ T)
    (he : ∀ (K : CompHaus.{u}) (f : C(K, T)), Continuous fun k ↦ e.symm (f k)) :
    Continuous fun x : kify T ↦ e.symm (fromK x) :=
  continuous_def.2 fun _ hU ↦ (isOpen_kify_iff T _).2 fun K f ↦ hU.preimage (he K f)

/-- `kX` is a k-space: every compactly closed subset of `kX` is closed in `kX`. -/
theorem isClosed_kify_of_compactlyClosed (A : Set (kify T))
    (hA : ∀ (K : CompHaus.{u}) (f : C(K, kify T)), IsClosed (f ⁻¹' A)) : IsClosed A :=
  (isClosed_kify_iff T A).2 fun K f ↦ hA K (liftCompHaus T K f)

/-- `kX` is compactly generated in Mathlib's sense. -/
theorem uCompactlyGeneratedSpace_kify : UCompactlyGeneratedSpace.{u} (kify T) :=
  (isGeneratedBy_iff _).1 (kify T).property

/-- The topology of a k-space is its own k-ification: on a k-space `Y` the identity function
`kY → Y` is a homeomorphism. -/
def kifyHomeomorph (Y : Type u) [TopologicalSpace Y] [IsGeneratedBy KTest.{u} Y] :
    kify Y ≃ₜ Y :=
  IsGeneratedBy.homeomorph (X := KTest.{u}) (Y := Y)

/-- The homeomorphism `kY ≃ Y` of a k-space is the identity function. -/
theorem kifyHomeomorph_apply (Y : Type u) [TopologicalSpace Y] [IsGeneratedBy KTest.{u} Y]
    (y : kify Y) : kifyHomeomorph Y y = fromK y :=
  rfl

/-- `k(kX) = kX`: the identity function is a homeomorphism from the k-ification of `kX` to
`kX`. -/
def kifyKifyHomeomorph : kify (kify T) ≃ₜ kify T :=
  kifyHomeomorph (kify T)

/-- The homeomorphism `k(kX) ≃ kX` is the identity function. -/
theorem kifyKifyHomeomorph_apply (x : kify (kify T)) : kifyKifyHomeomorph T x = fromK x :=
  rfl

/-- A compact Hausdorff space is its own k-ification. -/
def kifyCompHausHomeomorph (K : CompHaus.{u}) : kify K ≃ₜ K :=
  kifyHomeomorph K

/-- In the words of the source: a subset `A` of `X` is closed in `kX`, for the topology that the
object `kify X` of `KTop` carries, exactly when it is compactly closed in `X`. -/
theorem isClosed_image_toK_iff (A : Set T) :
    IsClosed[(kify T).obj.str] (toK (T := T) '' A) ↔
      ∀ (K : CompHaus.{u}) (f : C(K, T)), IsClosed (f ⁻¹' A) := by
  refine (isClosed_kify_iff T (toK (T := T) '' A)).trans (forall₂_congr fun K f ↦ ?_)
  have h : (fun k ↦ toK (f k)) ⁻¹' (toK (T := T) '' A) = f ⁻¹' A := by
    ext k
    exact (WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := T)).symm.injective.mem_set_image
  exact Iff.of_eq (congrArg _ h)

end Kify

/-- `kX` is the compactly generated space that the functor `TopCat.toCompactlyGenerated` attaches
to `X`: under the equivalence of `KTop` with Mathlib's category of compactly generated spaces the
two have the same underlying space, the set `X` with its compactly generated topology. -/
theorem toTop_toCompactlyGenerated_kify (X : TopCat.{u}) :
    (toCompactlyGenerated.obj (kify X)).toTop =
      (TopCat.toCompactlyGenerated.{u, u}.obj X).toTop :=
  kify_eq_toCompactlyGenerated X

section Functor

variable {S T V : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V]

/-- The k-ification of a continuous map `f : X → Y`: the same function, as a map `kX → kY`. -/
def kifyMap (f : C(S, T)) : kify S ⟶ kify T :=
  mk (fun x ↦ toK (f (fromK x)))
    (continuous_toK_comp _ (f.continuous.comp WithGeneratedByTopology.continuous_equiv))

/-- `kf` is the same function as `f`. -/
theorem kifyMap_apply (f : C(S, T)) (x : kify S) : fromK (ap (kifyMap f) x) = f (fromK x) :=
  rfl

/-- k-ification preserves identities. -/
theorem kifyMap_id : kifyMap (ContinuousMap.id S) = 𝟙 (kify S) :=
  hom_ext' fun _ ↦ rfl

/-- k-ification preserves composition. -/
theorem kifyMap_comp (f : C(S, T)) (g : C(T, V)) :
    kifyMap (g.comp f) = kifyMap f ≫ kifyMap g :=
  hom_ext' fun _ ↦ rfl

/-- The coreflection: continuous maps from a k-space `A` to `X` are the same as maps of k-spaces
`A → kX`, by composition with the identity function `kX → X`. -/
def kifyHomEquiv (A : KTop.{u}) (T : Type u) [TopologicalSpace T] : (A ⟶ kify T) ≃ C(A, T) where
  toFun g := (kifyCounit T).comp g.hom.hom
  invFun f := mk (fun a ↦ toK (f a)) (continuous_toK_comp _ f.continuous)
  left_inv _ := hom_ext' fun _ ↦ rfl
  right_inv _ := rfl

/-- The bijection of the coreflection is composition with the counit `kX → X`. -/
theorem kifyHomEquiv_apply (A : KTop.{u}) (g : A ⟶ kify T) (a : A) :
    kifyHomEquiv A T g a = kifyCounit T (ap g a) :=
  rfl

/-- The bijection of the coreflection is natural in `X`. -/
theorem kifyHomEquiv_comp (A : KTop.{u}) (g : A ⟶ kify S) (f : C(S, T)) :
    kifyHomEquiv A T (g ≫ kifyMap f) = f.comp (kifyHomEquiv A S g) :=
  rfl

end Functor

section Cocountable

/-- The real line with the cocountable topology: the closed sets are the countable sets and the
whole line. -/
def CocountableReal : Type := ℝ

/-- The cocountable topology on the real line. -/
@[reducible]
def cocountableTopology : TopologicalSpace CocountableReal :=
  TopologicalSpace.ofClosed {s : Set ℝ | s.Countable ∨ s = Set.univ}
    (Or.inl Set.countable_empty)
    (fun A hA ↦ by
      by_cases h : ∃ s ∈ A, s.Countable
      · obtain ⟨s, hs, hsc⟩ := h
        exact Or.inl (hsc.mono (Set.sInter_subset_of_mem hs))
      · refine Or.inr (Set.sInter_eq_univ.2 fun s hs ↦ ?_)
        exact (hA hs).resolve_left fun hsc ↦ h ⟨s, hs, hsc⟩)
    (fun s hs t ht ↦ by
      rcases hs with hs | rfl
      · rcases ht with ht | rfl
        · exact Or.inl (hs.union ht)
        · exact Or.inr (Set.union_univ s)
      · exact Or.inr (Set.univ_union t))

attribute [local instance] cocountableTopology

/-- The closed sets of the cocountable line are the countable sets and the whole line. -/
theorem isClosed_cocountableReal_iff (s : Set CocountableReal) :
    IsClosed s ↔ s.Countable ∨ s = Set.univ := by
  rw [← isOpen_compl_iff]
  change sᶜᶜ ∈ {s : Set ℝ | s.Countable ∨ s = Set.univ} ↔ _
  rw [compl_compl]
  rfl

/-- A compact subset of the cocountable line is finite: an injective sequence in it would give a
decreasing sequence of nonempty closed subsets with empty intersection. -/
theorem finite_of_isCompact_cocountableReal {S : Set CocountableReal} (hS : IsCompact S) :
    S.Finite := by
  by_contra hinf
  have hinf' : S.Infinite := hinf
  let e : ℕ ↪ S := hinf'.natEmbedding S
  let C : ℕ → Set CocountableReal := fun n ↦ Set.range fun m : ℕ ↦ (e (n + m) : CocountableReal)
  have hCS : ∀ n, C n ⊆ S := by
    rintro n _ ⟨m, rfl⟩
    exact (e (n + m)).2
  have hCc : ∀ n, IsClosed (C n) := fun n ↦
    (isClosed_cocountableReal_iff _).2 (Or.inl (Set.countable_range _))
  have hne : (⋂ n, C n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C ?_ ?_ ?_ hCc
    · rintro n _ ⟨m, rfl⟩
      exact ⟨m + 1, by simp only [Nat.add_assoc, Nat.add_comm 1 m]⟩
    · exact fun n ↦ ⟨_, ⟨0, rfl⟩⟩
    · exact hS.of_isClosed_subset (hCc 0) (hCS 0)
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_iInter] at hx
  obtain ⟨m₀, hm₀⟩ := hx 0
  obtain ⟨m₁, hm₁⟩ := hx (m₀ + 1)
  have h : e (0 + m₀) = e (m₀ + 1 + m₁) := Subtype.ext (hm₀.trans hm₁.symm)
  have := e.injective h
  omega

/-- Points of the cocountable line are closed. -/
theorem isClosed_singleton_cocountableReal (x : CocountableReal) : IsClosed ({x} : Set _) :=
  (isClosed_cocountableReal_iff _).2 (Or.inl (Set.countable_singleton x))

/-- Every subset of the cocountable line is closed in its k-ification, which is therefore
discrete: a continuous map from a compact space has finite image, and its fibres are closed. -/
theorem isClosed_kify_cocountableReal (A : Set (kify CocountableReal)) : IsClosed A := by
  rw [isClosed_kify_iff]
  intro K f
  have hfin : (Set.range f).Finite :=
    finite_of_isCompact_cocountableReal (isCompact_range f.continuous)
  have h : (fun k ↦ toK (f k)) ⁻¹' A = ⋃ x ∈ Set.range f ∩ toK ⁻¹' A, f ⁻¹' {x} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_range, exists_prop]
    constructor
    · intro hk
      exact ⟨f k, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
  rw [h]
  exact (hfin.subset Set.inter_subset_left).isClosed_biUnion fun x _ ↦
    (isClosed_singleton_cocountableReal x).preimage f.continuous

/-- The complement of a point is not closed in the cocountable line. -/
theorem not_isClosed_compl_singleton_cocountableReal :
    ¬ IsClosed ({(0 : ℝ)}ᶜ : Set CocountableReal) := by
  rw [isClosed_cocountableReal_iff]
  rintro (h | h)
  · refine Cardinal.not_countable_real ?_
    have : (Set.univ : Set ℝ) = {(0 : ℝ)}ᶜ ∪ {(0 : ℝ)} := (Set.compl_union_self _).symm
    rw [this]
    exact Set.Countable.union h (Set.countable_singleton (0 : ℝ))
  · have : (0 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
      rw [show ({(0 : ℝ)}ᶜ : Set ℝ) = Set.univ from h]
      trivial
    exact this rfl

/-- The k-ification can be strictly finer: no continuous map from the cocountable line to its
k-ification is the identity function, so the counit is not a homeomorphism. -/
theorem not_exists_continuousMap_kify_cocountableReal :
    ¬ ∃ g : C(CocountableReal, kify CocountableReal),
      ∀ x, kifyCounit CocountableReal (g x) = x := by
  rintro ⟨g, hg⟩
  refine not_isClosed_compl_singleton_cocountableReal ?_
  have h := (isClosed_kify_cocountableReal (toK '' ({(0 : ℝ)}ᶜ : Set CocountableReal))).preimage
    g.continuous
  convert h using 1
  ext x
  rw [Set.mem_preimage]
  constructor
  · intro hx
    exact ⟨x, hx, (WithGeneratedByTopology.equiv (X := KTest.{0})
      (Y := CocountableReal)).injective (hg x).symm⟩
  · rintro ⟨y, hy, hxy⟩
    have : y = x := by
      have := congrArg (kifyCounit CocountableReal) hxy
      rwa [hg] at this
    exact this ▸ hy

/-- The cocountable line is not a k-space. -/
theorem not_isGeneratedBy_cocountableReal : ¬ IsGeneratedBy KTest.{0} CocountableReal :=
  fun h ↦ not_exists_continuousMap_kify_cocountableReal
    ⟨⟨toK, h.continuous_equiv_symm⟩, fun _ ↦ rfl⟩

/-- The real line with its usual topology is a k-space, so it is its own k-ification. -/
def kifyRealHomeomorph : kify ℝ ≃ₜ ℝ :=
  have : IsGeneratedBy KTest.{0} ℝ := (isGeneratedBy_iff ℝ).2 inferInstance
  kifyHomeomorph ℝ

end Cocountable

end KTop.Sanity
