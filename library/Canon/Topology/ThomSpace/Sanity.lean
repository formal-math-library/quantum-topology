import Canon.Topology.ThomSpace
import Canon.Lemmas.FoundationalLemmas.Thom.SpaceOverPoint
import Canon.Lemmas.FoundationalLemmas.Thom.TrivialBundle
import Canon.Lemmas.RelativeCohomology.SphereLineBundle
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for the Thom space of a vector bundle

The mapping cone `E ∪ C(E − B)`: its points are those of the total space, those of the cone and
the cone point, glued exactly along `(v, 0) ~ v` and `(v, 1) ~ ∗`; the total space embeds, the
cone point is new, and the inclusion of `E − B` becomes null-homotopic. Maps out of it are the
maps out of the total space with a homotopy on `E − B` to a constant map (the property of a
homotopy cofibre). In rank zero the Thom space is the base with a disjoint base point; when the
fibres are not zero it is path connected and the cone point is not isolated. The last tests say
the same of the pointed space `thomSpace`: the total space is a closed subspace, the base point
a closed point outside it, the cofibre property, the value `B₊` in rank zero. Examples: the
`0`-sphere over a point, the trivial bundles `B × ℝ⁰` and `B × ℝ`, the line over a point, and
the `n`-sphere as the Thom space of `ℝⁿ` over a point, up to homotopy, and `B₊ ∧ S^V` as that
of the trivial bundle with fibre `V`; over the empty base a point; the tautological bundle over
the Riemann sphere.
-/

namespace VectorBundle

open Bundle CategoryTheory unitInterval

universe u v w

section Points

variable {B : Type u} {F : Type w} {E : B → Type v} [∀ x, AddCommGroup (E x)]

/-- A point of the total space lies off the zero section exactly when its vector is not zero. -/
theorem mem_zeroSectionCompl_iff (v : TotalSpace F E) : v ∈ zeroSectionCompl F E ↔ v.2 ≠ 0 := by
  refine ⟨fun h h0 => h ⟨v.proj, ?_⟩, fun h ⟨x, hx⟩ => h ?_⟩
  · obtain ⟨x, e⟩ := v
    exact congrArg (TotalSpace.mk x) h0.symm
  · subst hx
    rfl

namespace ThomSpace

/-- Every point of the mapping cone is a point of the total space, a point of the cone, or the
cone point. -/
theorem exists_rep (x : ThomSpace F E) :
    (∃ v, x = ofTotalSpace v) ∨ (∃ p, x = cone p) ∨ x = conePoint F E := by
  induction x using Quot.ind with
  | mk a =>
    rcases a with v | p | _
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · exact Or.inr (Or.inr rfl)

/-- The bottom of the cone is glued to the total space: `(v, 0) ~ v`. -/
theorem cone_zero (v : zeroSectionCompl F E) : cone (v, 0) = ofTotalSpace (v : TotalSpace F E) :=
  Quot.sound ⟨v, Or.inl ⟨rfl, rfl⟩⟩

/-- The top of the cone is collapsed to the cone point: `(v, 1) ~ ∗`. -/
theorem cone_one (v : zeroSectionCompl F E) : cone (v, 1) = conePoint F E :=
  Quot.sound ⟨v, Or.inr ⟨rfl, rfl⟩⟩

/-- The height of a point of the mapping cone is well defined: `0` on the total space, `t` at the
point `(v, t)` of the cone, and `1` at the cone point. -/
theorem exists_height : ∃ ht : ThomSpace F E → I, (∀ v, ht (ofTotalSpace v) = 0) ∧
    (∀ p, ht (cone p) = p.2) ∧ ht (conePoint F E) = 1 :=
  ⟨Quot.lift (Sum.elim (fun _ => 0) (Sum.elim (fun p => p.2) fun _ => 1)) fun _ _ h => by
    obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> rfl, fun _ => rfl, fun _ => rfl, rfl⟩

open Classical in
/-- The vector under a point of the mapping cone below the cone point is well defined: `v` at
the point `v` of the total space and at the points `(v, t)`, `t < 1`, of the cone. -/
theorem exists_vector : ∃ vec : ThomSpace F E → Option (TotalSpace F E),
    (∀ v, vec (ofTotalSpace v) = some v) ∧
    (∀ p, vec (cone p) = if p.2 = 1 then none else some (p.1 : TotalSpace F E)) ∧
    vec (conePoint F E) = none :=
  ⟨Quot.lift (Sum.elim some (Sum.elim (fun p => if p.2 = 1 then none else some p.1) fun _ => none))
    fun _ _ h => by
      obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> simp, fun _ => rfl, fun _ => rfl, rfl⟩

/-- The total space embeds in the mapping cone: no two of its points are identified, unlike in
the quotient of the total space by the complement of the zero section. -/
theorem ofTotalSpace_injective :
    Function.Injective (ofTotalSpace : TotalSpace F E → ThomSpace F E) := fun v w h => by
  obtain ⟨vec, h1, -, -⟩ := exists_vector (F := F) (E := E)
  simpa [h1] using congrArg vec h

/-- The cone point is not a point of the total space. -/
theorem conePoint_notMem_range_ofTotalSpace :
    conePoint F E ∉ Set.range (ofTotalSpace : TotalSpace F E → ThomSpace F E) := fun ⟨v, h⟩ => by
  obtain ⟨ht, h1, -, h3⟩ := exists_height (F := F) (E := E)
  simpa [h1, h3] using congrArg ht h

/-- A point of the cone is the cone point exactly at the top of the cone. -/
theorem cone_eq_conePoint_iff (p : zeroSectionCompl F E × I) :
    cone p = conePoint F E ↔ p.2 = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ht, -, h2, h3⟩ := exists_height (F := F) (E := E)
    simpa [h2, h3] using congrArg ht h
  · obtain ⟨v, t⟩ := p
    obtain rfl : t = 1 := h
    exact cone_one v

/-- A point of the cone is a point of the total space exactly at the bottom of the cone, where
`(v, 0)` is the point `v`. -/
theorem cone_eq_ofTotalSpace_iff (p : zeroSectionCompl F E × I) (v : TotalSpace F E) :
    cone p = ofTotalSpace v ↔ p.2 = 0 ∧ (p.1 : TotalSpace F E) = v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ht, h1, h2, -⟩ := exists_height (F := F) (E := E)
    obtain ⟨vec, k1, k2, -⟩ := exists_vector (F := F) (E := E)
    have h0 : p.2 = 0 := by simpa [h1, h2] using congrArg ht h
    refine ⟨h0, ?_⟩
    simpa [k1, k2, h0] using congrArg vec h
  · obtain ⟨w, t⟩ := p
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ (w : TotalSpace F E) = v := h
    exact cone_zero w

/-- Two points of the cone are identified only at its top. -/
theorem cone_eq_cone_iff (p q : zeroSectionCompl F E × I) :
    cone p = cone q ↔ p = q ∨ (p.2 = 1 ∧ q.2 = 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ht, -, h2, -⟩ := exists_height (F := F) (E := E)
    obtain ⟨vec, -, k2, -⟩ := exists_vector (F := F) (E := E)
    have ht : p.2 = q.2 := by simpa [h2] using congrArg ht h
    by_cases h1 : p.2 = 1
    · exact Or.inr ⟨h1, ht ▸ h1⟩
    · have h1' : ¬ q.2 = 1 := ht ▸ h1
      have := congrArg vec h
      simp only [k2, h1, h1', if_false, Option.some.injEq] at this
      exact Or.inl (Prod.ext (Subtype.ext this) ht)
  · rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · rw [(cone_eq_conePoint_iff p).2 hp, (cone_eq_conePoint_iff q).2 hq]

end ThomSpace

end Points

section Topology

variable {B : Type u} {F : Type w} {E : B → Type v} [∀ x, AddCommGroup (E x)]
  [TopologicalSpace (TotalSpace F E)]

namespace ThomSpace

/-- The mapping cone has the quotient topology of the disjoint union of the total space, the
cylinder and the point. -/
theorem isQuotientMap_mk :
    @Topology.IsQuotientMap _ (ThomSpace F E) _ _ (Quot.mk (Rel F E)) :=
  isQuotientMap_quot_mk

/-- The inclusion of the total space in the mapping cone is continuous. -/
theorem continuous_ofTotalSpace :
    Continuous (ofTotalSpace : TotalSpace F E → ThomSpace F E) :=
  isQuotientMap_mk.continuous.comp continuous_inl

/-- The map of the cylinder onto the cone is continuous. -/
theorem continuous_cone : Continuous (cone : zeroSectionCompl F E × I → ThomSpace F E) :=
  isQuotientMap_mk.continuous.comp (continuous_inr.comp continuous_inl)

/-- The Thom space is a homotopy cofibre: the inclusion of `E − B` into the total space becomes
null-homotopic in it, by the homotopy that pushes `E − B` up the cone to the cone point. -/
theorem nullhomotopic_ofTotalSpace_comp_val :
    (⟨fun v : zeroSectionCompl F E => ofTotalSpace (v : TotalSpace F E),
      continuous_ofTotalSpace.comp continuous_subtype_val⟩ :
        C(zeroSectionCompl F E, ThomSpace F E)).Nullhomotopic :=
  ⟨conePoint F E, ⟨{
    toFun := fun p => cone (p.2, p.1)
    continuous_toFun := continuous_cone.comp (continuous_snd.prodMk continuous_fst)
    map_zero_left := fun v => cone_zero v
    map_one_left := fun v => cone_one v }⟩⟩

/-- The mapping cone property: a map `f` from the total space to a space `Y`, with a homotopy
`H` on `E − B` from `f` to the constant map at a point `y`, extends uniquely to a map from the
Thom space that is `H` on the cone and sends the cone point to `y`. -/
theorem existsUnique_lift {Y : Type*} [TopologicalSpace Y] (f : C(TotalSpace F E, Y)) (y : Y)
    (H : C(zeroSectionCompl F E × I, Y)) (h0 : ∀ v, H (v, 0) = f v) (h1 : ∀ v, H (v, 1) = y) :
    ∃! g : C(ThomSpace F E, Y),
      (∀ v, g (ofTotalSpace v) = f v) ∧ (∀ p, g (cone p) = H p) ∧ g (conePoint F E) = y := by
  refine ⟨⟨Quot.lift (Sum.elim f (Sum.elim H fun _ => y)) fun _ _ h => ?_, ?_⟩,
    ⟨fun _ => rfl, fun _ => rfl, rfl⟩, fun g hg => ?_⟩
  · obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact h0 v
    · exact h1 v
  · exact isQuotientMap_mk.continuous_iff.2
      (f.continuous.sumElim (H.continuous.sumElim continuous_const))
  · ext x
    induction x using Quot.ind with
    | mk a =>
      rcases a with v | p | _
      · exact hg.1 v
      · exact hg.2.1 p
      · exact hg.2.2

/-- The cone point is isolated in the Thom space exactly when the complement of the zero section
is empty. -/
theorem isOpen_singleton_conePoint_iff :
    IsOpen ({conePoint F E} : Set (ThomSpace F E)) ↔ zeroSectionCompl F E = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hc : Continuous fun t : I => (cone (⟨v, hv⟩, t) : ThomSpace F E) :=
      continuous_cone.comp (continuous_const.prodMk continuous_id)
    have ho : IsOpen ({1} : Set I) := by
      convert h.preimage hc using 1
      ext t
      simp [cone_eq_conePoint_iff]
    rcases isClopen_iff.1 (⟨isClosed_singleton, ho⟩ : IsClopen ({1} : Set I)) with h' | h'
    · exact Set.singleton_ne_empty _ h'
    · have : (0 : I) ∈ ({1} : Set I) := h' ▸ Set.mem_univ _
      exact zero_ne_one (α := I) this
  · intro h
    rw [← (isQuotientMap_mk (F := F) (E := E)).isOpen_preimage, isOpen_sum_iff]
    constructor
    · convert isOpen_empty using 1
      ext v
      exact iff_of_false (fun hv : ofTotalSpace v = conePoint F E =>
        conePoint_notMem_range_ofTotalSpace ⟨v, hv⟩) id
    · rw [isOpen_sum_iff]
      constructor
      · convert isOpen_empty using 1
        ext p
        exact iff_of_false (fun _ => (h ▸ p.1.2 : (p.1 : TotalSpace F E) ∈ (∅ : Set _))) id
      · convert isOpen_univ using 1
        ext _
        exact iff_of_true rfl trivial

end ThomSpace

end Topology

section Bundle

variable {B : Type u} {F : Type w} {E : B → Type v} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The underlying space of the Thom space is the mapping cone with its quotient topology. -/
theorem thomSpace_right : (thomSpace F E).right = TopCat.of (ThomSpace F E) :=
  rfl

/-- The base point of the Thom space is the cone point. -/
theorem thomSpace_hom_apply (x : PUnit) :
    (thomSpace F E).hom x = ThomSpace.conePoint F E :=
  rfl

/-- The complement of the zero section is open in the total space of a vector bundle. -/
theorem isOpen_zeroSectionCompl : IsOpen (zeroSectionCompl F E) := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  set e := trivializationAt F E v.proj
  have hmem : v ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt F E v.proj)
  have key : ∀ w ∈ e.source, ((e w).2 ≠ 0 ↔ w ∈ zeroSectionCompl F E) := fun w hw => by
    rw [mem_zeroSectionCompl_iff]
    have hw' : w.proj ∈ e.baseSet := e.mem_source.1 hw
    have h : (e w).2 = e.continuousLinearEquivAt ℝ w.proj hw' w.2 := by
      rw [e.continuousLinearEquivAt_apply ℝ]
    rw [h]
    exact (e.continuousLinearEquivAt ℝ w.proj hw').map_ne_zero_iff
  have h2 : {w | (e w).2 ≠ 0} ∈ nhds v :=
    (continuous_snd.continuousAt.comp (e.continuousAt hmem)).preimage_mem_nhds
      (isOpen_ne.mem_nhds ((key v hmem).2 hv))
  filter_upwards [e.open_source.mem_nhds hmem, h2] with w hw1 hw2 using (key w hw1).1 hw2

/-- In rank zero the Thom space is the base with a disjoint base point: it is homeomorphic to
the disjoint union of the base and a point, the cone point going to the added point and the
points of the total space to their base points. -/
theorem ThomSpace.exists_homeomorph_sum_of_subsingleton [∀ x, Subsingleton (E x)] :
    ∃ e : ThomSpace F E ≃ₜ B ⊕ Unit, e (ThomSpace.conePoint F E) = Sum.inr () ∧
      ∀ v : TotalSpace F E, e (ThomSpace.ofTotalSpace v) = Sum.inl v.proj := by
  have hempty : ∀ v : zeroSectionCompl F E, False := fun v =>
    (mem_zeroSectionCompl_iff v.1).1 v.2 (Subsingleton.elim _ _)
  refine ⟨{
    toFun := Quot.lift (Sum.elim (fun v => Sum.inl v.proj)
      (Sum.elim (fun p => Sum.inl p.1.1.proj) fun _ => Sum.inr ())) fun _ _ h => by
        obtain ⟨v, -⟩ := h
        exact (hempty v).elim
    invFun := Sum.elim (fun x => ThomSpace.ofTotalSpace (zeroSection F E x))
      fun _ => ThomSpace.conePoint F E
    left_inv := fun x => by
      induction x using Quot.ind with
      | mk a =>
        rcases a with v | p | _
        · exact congrArg ThomSpace.ofTotalSpace
            (TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
        · exact (hempty p.1).elim
        · rfl
    right_inv := fun x => by
      rcases x with x | _ <;> rfl
    continuous_toFun := ThomSpace.isQuotientMap_mk.continuous_iff.2
      ((continuous_inl.comp (FiberBundle.continuous_proj F E)).sumElim
        ((continuous_inl.comp ((FiberBundle.continuous_proj F E).comp
          (continuous_subtype_val.comp continuous_fst))).sumElim continuous_const))
    continuous_invFun := (ThomSpace.continuous_ofTotalSpace.comp
      (Bundle.Trivialization.continuous_zeroSection ℝ)).sumElim continuous_const },
    rfl, fun _ => rfl⟩

/-- If the model fibre is not zero, every fibre contains a vector that is not zero, joined to
the zero vector by a path in the total space. -/
theorem exists_joined_zeroSection_mem_zeroSectionCompl [Nontrivial F] (x : B) :
    ∃ w : TotalSpace F E, w ∈ zeroSectionCompl F E ∧ Joined (zeroSection F E x) w := by
  set e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  set L := e.continuousLinearEquivAt ℝ x hx
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  refine ⟨⟨x, L.symm f⟩, (mem_zeroSectionCompl_iff _).2
    (L.symm.map_ne_zero_iff.2 hf), ⟨{
      toFun := fun t => ⟨x, L.symm ((t : ℝ) • f)⟩
      continuous_toFun := (FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp
        (L.symm.continuous.comp (continuous_subtype_val.smul continuous_const))
      source' := by simp [zeroSection]
      target' := by simp }⟩⟩

/-- If the fibres are not zero the Thom space is path connected: every vector that is not zero
slides up the cone to the cone point, and every zero vector is first moved off the zero section
inside its fibre. -/
theorem ThomSpace.pathConnectedSpace [Nontrivial F] : PathConnectedSpace (ThomSpace F E) := by
  have hcone : ∀ p : zeroSectionCompl F E × I,
      Joined (ThomSpace.cone p) (ThomSpace.conePoint F E) := fun p => by
      rw [← ThomSpace.cone_one p.1]
      exact ⟨{
        toFun := fun s => ThomSpace.cone (p.1, max p.2 s)
        continuous_toFun := ThomSpace.continuous_cone.comp
          (continuous_const.prodMk (continuous_const.max continuous_id))
        source' := by rw [max_eq_left (show (0 : I) ≤ p.2 from unitInterval.nonneg p.2)]
        target' := by rw [max_eq_right (show p.2 ≤ (1 : I) from unitInterval.le_one p.2)] }⟩
  have hall : ∀ y : ThomSpace F E, Joined y (ThomSpace.conePoint F E) := fun y => by
    rcases ThomSpace.exists_rep y with ⟨v, rfl⟩ | ⟨p, rfl⟩ | rfl
    · by_cases hv : v ∈ zeroSectionCompl F E
      · rw [← ThomSpace.cone_zero ⟨v, hv⟩]
        exact hcone _
      · obtain ⟨w, hw, hj⟩ :=
          exists_joined_zeroSection_mem_zeroSectionCompl (F := F) (E := E) v.proj
        have hv0 : v = zeroSection F E v.proj := by
          have := not_not.1 (mt (mem_zeroSectionCompl_iff v).2 hv)
          exact TotalSpace.ext rfl (heq_of_eq this)
        rw [hv0]
        refine Joined.trans ⟨hj.somePath.map ThomSpace.continuous_ofTotalSpace⟩ ?_
        rw [← ThomSpace.cone_zero ⟨w, hw⟩]
        exact hcone _
    · exact hcone p
    · exact Joined.refl _
  exact ⟨⟨ThomSpace.conePoint F E⟩, fun y z => (hall y).trans (hall z).symm⟩

/-- If the fibres are not zero the underlying space of the Thom space is path connected. -/
theorem pathConnectedSpace_thomSpace_right [Nontrivial F] :
    PathConnectedSpace (thomSpace F E).right :=
  ThomSpace.pathConnectedSpace

/-- If the fibres are not zero and the base is not empty, the cone point is not isolated. -/
theorem ThomSpace.not_isOpen_singleton_conePoint [Nontrivial F] [Nonempty B] :
    ¬ IsOpen ({ThomSpace.conePoint F E} : Set (ThomSpace F E)) := fun h => by
  obtain ⟨w, hw, -⟩ :=
    exists_joined_zeroSection_mem_zeroSectionCompl (F := F) (E := E) (Classical.arbitrary B)
  rw [ThomSpace.isOpen_singleton_conePoint_iff] at h
  exact (h ▸ hw : w ∈ (∅ : Set _))

end Bundle

section Pointed

variable {B : Type u} {F : Type w} {E : B → Type v} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The total space is a closed subspace of the Thom space: its inclusion is a closed embedding,
whereas the quotient of the total space by the complement of the zero section identifies all the
vectors that are not zero. -/
theorem thomSpace_isClosedEmbedding_ofTotalSpace :
    @Topology.IsClosedEmbedding (TotalSpace F E) (thomSpace F E).right _ _
      ThomSpace.ofTotalSpace := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    ThomSpace.continuous_ofTotalSpace ThomSpace.ofTotalSpace_injective fun C hC => ?_
  change IsClosed ((ThomSpace.ofTotalSpace '' C : Set (ThomSpace F E)))
  rw [← (ThomSpace.isQuotientMap_mk (F := F) (E := E)).isClosed_preimage, isClosed_sum_iff]
  constructor
  · convert hC using 1
    ext v
    exact ⟨fun ⟨w, hw, h⟩ => ThomSpace.ofTotalSpace_injective h ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  · rw [isClosed_sum_iff]
    constructor
    · have hcl : IsClosed {p : zeroSectionCompl F E × I | p.2 = 0 ∧ (p.1 : TotalSpace F E) ∈ C} :=
        (isClosed_singleton.preimage continuous_snd).inter
          (hC.preimage (continuous_subtype_val.comp continuous_fst))
      convert hcl using 1
      ext p
      constructor
      · rintro ⟨w, hw, h⟩
        obtain ⟨h0, h1⟩ := (ThomSpace.cone_eq_ofTotalSpace_iff p w).1 h.symm
        exact ⟨h0, h1 ▸ hw⟩
      · rintro ⟨h0, h1⟩
        exact ⟨_, h1, ((ThomSpace.cone_eq_ofTotalSpace_iff p _).2 ⟨h0, rfl⟩).symm⟩
    · convert isClosed_empty using 1
      ext u
      exact iff_of_false (fun ⟨w, _, h⟩ =>
        ThomSpace.conePoint_notMem_range_ofTotalSpace ⟨w, h⟩) id

/-- The base point of the Thom space is a closed point outside the total space. In the quotient
of the total space of a line bundle by the complement of the zero section the collapsed point is
open and, over a base that is not empty, not closed. -/
theorem thomSpace_isClosed_singleton_hom (x : PUnit) :
    IsClosed ({(thomSpace F E).hom x} : Set (thomSpace F E).right) ∧
      (thomSpace F E).hom x ∉
        Set.range (ThomSpace.ofTotalSpace : TotalSpace F E → (thomSpace F E).right) := by
  refine ⟨?_, ThomSpace.conePoint_notMem_range_ofTotalSpace⟩
  change IsClosed ({ThomSpace.conePoint F E} : Set (ThomSpace F E))
  rw [← (ThomSpace.isQuotientMap_mk (F := F) (E := E)).isClosed_preimage, isClosed_sum_iff]
  constructor
  · convert isClosed_empty using 1
    ext v
    exact iff_of_false (fun hv : ThomSpace.ofTotalSpace v = ThomSpace.conePoint F E =>
      ThomSpace.conePoint_notMem_range_ofTotalSpace ⟨v, hv⟩) id
  · rw [isClosed_sum_iff]
    constructor
    · have hcl : IsClosed {p : zeroSectionCompl F E × I | p.2 = 1} :=
        isClosed_singleton.preimage continuous_snd
      convert hcl using 1
      ext p
      exact ThomSpace.cone_eq_conePoint_iff p
    · convert isClosed_univ using 1
      ext _
      exact iff_of_true rfl trivial

/-- The Thom space is the homotopy cofibre of the inclusion of `E − B` in `E`: a map `f` from
the total space to a space `Y`, with a homotopy `H` on `E − B` from `f` to the constant map at
`y`, extends to exactly one map from the Thom space that is `H` on the cone and sends the base
point to `y`. -/
theorem thomSpace_existsUnique_lift {Y : Type*} [TopologicalSpace Y] (f : C(TotalSpace F E, Y))
    (y : Y) (H : C(zeroSectionCompl F E × I, Y)) (h0 : ∀ v, H (v, 0) = f v)
    (h1 : ∀ v, H (v, 1) = y) :
    ∃! g : C((thomSpace F E).right, Y), (∀ v, g (ThomSpace.ofTotalSpace v) = f v) ∧
      (∀ p, g (ThomSpace.cone p) = H p) ∧ ∀ x, g ((thomSpace F E).hom x) = y := by
  obtain ⟨g, hg, huniq⟩ := ThomSpace.existsUnique_lift f y H h0 h1
  exact ⟨g, ⟨hg.1, hg.2.1, fun _ => hg.2.2⟩,
    fun g' hg' => huniq g' ⟨hg'.1, hg'.2.1, hg'.2.2 PUnit.unit⟩⟩

/-- In rank zero the Thom space is the base with a disjoint base point `B₊`: a homeomorphism
with the disjoint union of the base and a point carries the base point to the added point and
the zero vectors to their base points. -/
theorem thomSpace_exists_homeomorph_sum_of_subsingleton [∀ x, Subsingleton (E x)] :
    ∃ e : (thomSpace F E).right ≃ₜ B ⊕ Unit, (∀ x, e ((thomSpace F E).hom x) = Sum.inr ()) ∧
      ∀ v : TotalSpace F E, e (ThomSpace.ofTotalSpace v) = Sum.inl v.proj := by
  obtain ⟨e, he, hv⟩ := ThomSpace.exists_homeomorph_sum_of_subsingleton (F := F) (E := E)
  exact ⟨e, fun _ => he, hv⟩

/-- If the fibres are not zero and the base is not empty, the base point of the Thom space is
not isolated: the cone joins it to the vectors that are not zero. -/
theorem thomSpace_not_isOpen_singleton_hom [Nontrivial F] [Nonempty B] (x : PUnit) :
    ¬ IsOpen ({(thomSpace F E).hom x} : Set (thomSpace F E).right) :=
  ThomSpace.not_isOpen_singleton_conePoint

/-- The gluing of the Thom space: a point `(v, t)` of the cone is the base point exactly for
`t = 1`, it is the point `w` of the total space exactly for `t = 0` and `v = w`, and two points of
the cone are the same exactly when they are equal or both at the top. -/
theorem thomSpace_cone_eq_iff (x : PUnit) (p q : zeroSectionCompl F E × I)
    (w : TotalSpace F E) :
    ((ThomSpace.cone p : (thomSpace F E).right) = (thomSpace F E).hom x ↔ p.2 = 1) ∧
      ((ThomSpace.cone p : (thomSpace F E).right) = ThomSpace.ofTotalSpace w ↔
        p.2 = 0 ∧ (p.1 : TotalSpace F E) = w) ∧
      ((ThomSpace.cone p : (thomSpace F E).right) = ThomSpace.cone q ↔
        p = q ∨ (p.2 = 1 ∧ q.2 = 1)) :=
  ⟨ThomSpace.cone_eq_conePoint_iff p, ThomSpace.cone_eq_ofTotalSpace_iff p w,
    ThomSpace.cone_eq_cone_iff p q⟩

/-- The Thom space has the quotient topology of the disjoint union of the total space, the
cylinder and the base point, and these three cover it. -/
theorem thomSpace_isQuotientMap (x : PUnit) :
    @Topology.IsQuotientMap ((TotalSpace F E) ⊕ (zeroSectionCompl F E × I) ⊕ Unit)
      (thomSpace F E).right _ _
      (Sum.elim ThomSpace.ofTotalSpace
        (Sum.elim ThomSpace.cone fun _ => (thomSpace F E).hom x)) := by
  have h : Sum.elim ThomSpace.ofTotalSpace (Sum.elim ThomSpace.cone fun _ : Unit =>
      ThomSpace.conePoint F E) = Quot.mk (ThomSpace.Rel F E) := by
    funext a
    rcases a with v | p | _ <;> rfl
  exact h.symm ▸ ThomSpace.isQuotientMap_mk (F := F) (E := E)

end Pointed

section Examples

variable (B : Type u) [TopologicalSpace B]

/-- Example: the Thom space of the bundle of rank zero over a point is the `0`-sphere: two
points with the discrete topology, one of them the base point. -/
theorem thomSpace_rank_zero_over_point :
    ∃ e : (thomSpace (Fin 0 → ℝ) (Bundle.Trivial Unit (Fin 0 → ℝ))).right ≃ₜ Unit ⊕ Unit,
      ∀ x, e ((thomSpace (Fin 0 → ℝ) (Bundle.Trivial Unit (Fin 0 → ℝ))).hom x) = Sum.inr () := by
  obtain ⟨e, he, -⟩ := thomSpace_exists_homeomorph_sum_of_subsingleton
    (F := Fin 0 → ℝ) (E := Bundle.Trivial Unit (Fin 0 → ℝ))
  exact ⟨e, he⟩

/-- Example: the Thom space of the trivial bundle `B × ℝ⁰` of rank zero is `B` with a disjoint
base point. -/
theorem thomSpace_trivial_rank_zero :
    ∃ e : (thomSpace (Fin 0 → ℝ) (Bundle.Trivial B (Fin 0 → ℝ))).right ≃ₜ B ⊕ Unit,
      (∀ x, e ((thomSpace (Fin 0 → ℝ) (Bundle.Trivial B (Fin 0 → ℝ))).hom x) = Sum.inr ()) ∧
        ∀ v, e (ThomSpace.ofTotalSpace v) = Sum.inl v.proj :=
  thomSpace_exists_homeomorph_sum_of_subsingleton

/-- Example: the Thom space of the trivial line bundle `B × ℝ` is path connected, whatever the
base, and so it is not the base with a disjoint base point unless the base is empty. -/
theorem thomSpace_trivial_line_pathConnectedSpace :
    PathConnectedSpace (thomSpace ℝ (Bundle.Trivial B ℝ)).right :=
  pathConnectedSpace_thomSpace_right

/-- Example: over an empty base the Thom space is a single point, the base point, whatever the
rank. -/
theorem thomSpace_subsingleton_of_isEmpty {F : Type w} {E : B → Type v} [IsEmpty B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] :
    ∀ y : (thomSpace F E).right, y = (thomSpace F E).hom PUnit.unit := fun y => by
  rcases ThomSpace.exists_rep (y : ThomSpace F E) with ⟨v, -⟩ | ⟨p, -⟩ | h
  · exact isEmptyElim v.proj
  · exact isEmptyElim p.1.1.proj
  · exact h

/-- Example: the Thom space of a bundle that is not trivial, the tautological bundle over the
Riemann sphere, is path connected. -/
theorem thomSpace_sphereLine_pathConnectedSpace :
    PathConnectedSpace (thomSpace ℂ Bundle.sphereLine.Fiber).right :=
  pathConnectedSpace_thomSpace_right

/-- The total space of a line bundle is not its Thom space: in the Thom space of the real line
over a point the base point lies outside the line, and it is a closed point that is not
isolated. -/
theorem thomSpace_line_over_point (x : PUnit) :
    (thomSpace ℝ (Bundle.Trivial Unit ℝ)).hom x ∉ Set.range (ThomSpace.ofTotalSpace :
        TotalSpace ℝ (Bundle.Trivial Unit ℝ) → (thomSpace ℝ (Bundle.Trivial Unit ℝ)).right) ∧
      IsClosed ({(thomSpace ℝ (Bundle.Trivial Unit ℝ)).hom x} : Set (thomSpace _ _).right) ∧
      ¬ IsOpen ({(thomSpace ℝ (Bundle.Trivial Unit ℝ)).hom x} : Set (thomSpace _ _).right) :=
  ⟨(thomSpace_isClosed_singleton_hom x).2, (thomSpace_isClosed_singleton_hom x).1,
    thomSpace_not_isOpen_singleton_hom x⟩

/-- The value over a point: the Thom space of `ℝⁿ` is homotopy equivalent to the `n`-sphere, the
unit sphere of `ℝⁿ⁺¹`. -/
theorem thomSpace_euclidean_over_point (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (thomSpace (Fin n → ℝ) (Bundle.Trivial Unit (Fin n → ℝ))).right
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  FoundationalLemmas.Thom.nonempty_homotopyEquiv_sphere n

/-- The value over a point, with base points: the Thom space of a finite-dimensional space `V`
is the one-point compactification of `V` up to a homotopy that fixes the base point, a vector
going to itself and the base point to `∞`. -/
theorem thomSpace_over_point_onePoint (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ (f : C((thomSpace V (Bundle.Trivial Unit V)).right, OnePoint V))
      (g : C(OnePoint V, (thomSpace V (Bundle.Trivial Unit V)).right)),
      (∀ x, f ((thomSpace V (Bundle.Trivial Unit V)).hom x) = OnePoint.infty) ∧
        (∀ x, g OnePoint.infty = (thomSpace V (Bundle.Trivial Unit V)).hom x) ∧
        (∀ v : TotalSpace V (Bundle.Trivial Unit V),
          f (ThomSpace.ofTotalSpace v) = ((v.2 : V) : OnePoint V)) ∧
        f.comp g = ContinuousMap.id _ ∧
        (g.comp f).HomotopicRel (ContinuousMap.id _)
          (Set.range (thomSpace V (Bundle.Trivial Unit V)).hom) :=
  FoundationalLemmas.Thom.exists_pointed_homotopy_inverse_onePoint V

/-- The Thom space of the real line over a point is a circle up to homotopy: it is neither
contractible nor simply connected. -/
theorem thomSpace_line_over_point_circle :
    Nonempty (ContinuousMap.HomotopyEquiv (thomSpace ℝ (Bundle.Trivial Unit ℝ)).right Circle) ∧
      ¬ ContractibleSpace (thomSpace ℝ (Bundle.Trivial Unit ℝ)).right ∧
      ¬ SimplyConnectedSpace (thomSpace ℝ (Bundle.Trivial Unit ℝ)).right :=
  ⟨FoundationalLemmas.Thom.nonempty_homotopyEquiv_circle,
    FoundationalLemmas.Thom.not_contractibleSpace_line,
    FoundationalLemmas.Thom.not_simplyConnectedSpace_line⟩

/-- The trivial bundle with a finite-dimensional fibre `V` over any base `B`: its Thom space is
the smash product of `B` with a point added and the one-point compactification of `V`, by maps
that keep the base points and are inverse up to a homotopy fixing the base point; a vector `v`
over `b` goes to the class of `(b, v)`. -/
theorem thomSpace_trivial_bundle_smash (B : Type) [TopologicalSpace B] (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (f : C((thomSpace V (Bundle.Trivial B V)).right,
        SmashProduct (Sum.inr () : B ⊕ Unit) (OnePoint.infty : OnePoint V)))
      (g : C(SmashProduct (Sum.inr () : B ⊕ Unit) (OnePoint.infty : OnePoint V),
        (thomSpace V (Bundle.Trivial B V)).right)),
      (∀ x, f ((thomSpace V (Bundle.Trivial B V)).hom x) =
          SmashProduct.base (Sum.inr () : B ⊕ Unit) (OnePoint.infty : OnePoint V)) ∧
        (∀ x, g (SmashProduct.base (Sum.inr () : B ⊕ Unit) (OnePoint.infty : OnePoint V)) =
          (thomSpace V (Bundle.Trivial B V)).hom x) ∧
        (∀ v : TotalSpace V (Bundle.Trivial B V), f (ThomSpace.ofTotalSpace v) =
          SmashProduct.mk (Sum.inr () : B ⊕ Unit) OnePoint.infty (Sum.inl v.proj)
            ((v.2 : V) : OnePoint V)) ∧
        f.comp g = ContinuousMap.id _ ∧
        (g.comp f).HomotopicRel (ContinuousMap.id _)
          (Set.range (thomSpace V (Bundle.Trivial B V)).hom) :=
  FoundationalLemmas.Thom.exists_pointed_homotopy_inverse_smash B V

end Examples

end VectorBundle
