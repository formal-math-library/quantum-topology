import Canon.Topology.VectorBundle.OrientationDoubleCover
import Canon.Topology.VectorBundle.OrientationLineBundle.Sanity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for the orientation double cover of a real vector bundle

* The laws of the cover: the deck transformation is a continuous involution without fixed
  points over the identity of the base, the fibres have two points, the projection is a
  covering map (`isCoveringMap_proj`), the degree is the rank of the charts.
* The topology: the two sheets of a linear chart are an open embedding onto the part of the
  cover over its base set, a sign-twisted frame is a continuous section exactly when the sign is
  locally constant, and any atlas of linear charts determines the topology.
* Examples: trivial bundles of any rank (the cover is `B × Bool`), a section over the real line
  that is not continuous, the tangent bundle of a manifold, and a bundle of non-constant rank.
-/

namespace Bundle.OrientationDoubleCoverSanity

universe u v w

open Module Bundle Topology

section Laws

variable {B : Type u} [TopologicalSpace B] {F : Type w} {V : B → Type v}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  (hV : IsRealVectorBundle F V)

theorem proj_mk (x : B) (o : Orientation ℝ (V x) (Fin (finrank ℝ (V x)))) :
    (orientationDoubleCover hV).2.1 ⟨x, o⟩ = x :=
  rfl

theorem deck_mk (x : B) (o : Orientation ℝ (V x) (Fin (finrank ℝ (V x)))) :
    (orientationDoubleCover hV).2.2.1 ⟨x, o⟩ = ⟨x, -o⟩ :=
  rfl

/-- The deck transformation covers the identity of the base. -/
theorem proj_deck (p : (orientationDoubleCover hV).1) :
    (orientationDoubleCover hV).2.1 ((orientationDoubleCover hV).2.2.1 p) =
      (orientationDoubleCover hV).2.1 p :=
  rfl

/-- The deck transformation is an involution. -/
theorem deck_deck (p : (orientationDoubleCover hV).1) :
    (orientationDoubleCover hV).2.2.1 ((orientationDoubleCover hV).2.2.1 p) = p := by
  obtain ⟨x, o⟩ := p
  exact congrArg (Sigma.mk x) (neg_neg o)

/-- The deck transformation has no fixed point. -/
theorem deck_ne (p : (orientationDoubleCover hV).1) :
    (orientationDoubleCover hV).2.2.1 p ≠ p := by
  obtain ⟨x, o⟩ := p
  intro h
  have h' : -o = o := eq_of_heq (Sigma.mk.inj h).2
  exact Module.Ray.ne_neg_self o h'.symm

/-- Two points of the cover over the same point of the base are equal or exchanged by the deck
transformation: the cover is two-sheeted. -/
theorem eq_or_eq_deck_of_proj_eq (p q : (orientationDoubleCover hV).1)
    (h : (orientationDoubleCover hV).2.1 p = (orientationDoubleCover hV).2.1 q) :
    q = p ∨ q = (orientationDoubleCover hV).2.2.1 p := by
  obtain ⟨x, o⟩ := p
  obtain ⟨y, o'⟩ := q
  obtain rfl : x = y := h
  have := hV.finiteDimensional x
  rcases o'.eq_or_eq_neg o (Fintype.card_fin _) with h | h
  · exact Or.inl (congrArg (Sigma.mk x) h)
  · exact Or.inr (congrArg (Sigma.mk x) h)

/-- The projection is onto. -/
theorem proj_surjective : Function.Surjective (orientationDoubleCover hV).2.1 := fun x => by
  have := hV.finiteDimensional x
  exact ⟨⟨x, (Module.finBasis ℝ (V x)).orientation⟩, rfl⟩

/-- The degree of the cover at a point in the base set of a linear chart of rank `n` is `n`. -/
theorem degree_eq_of_mem_baseSet {n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) :
    (orientationDoubleCover hV).2.2.2 x = n :=
  congrArg Nat.cast (he.finrank_eq hx)

end Laws

section Sheets

variable {B : Type u} [TopologicalSpace B] {F : Type w} {V : B → Type v}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  (hV : IsRealVectorBundle F V) {n n' : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}
  {e' : Trivialization (Fin n' → ℝ) (π F V)}

theorem proj_orientationSheet (he : IsLinearChart F V e) (p : e.baseSet × Bool) :
    (orientationDoubleCover hV).2.1 (he.orientationSheet p) = p.1 :=
  rfl

/-- The deck transformation exchanges the two sheets of a linear chart. -/
theorem deck_orientationSheet (he : IsLinearChart F V e) (p : e.baseSet × Bool) :
    (orientationDoubleCover hV).2.2.1 (he.orientationSheet p) =
      he.orientationSheet (p.1, !p.2) := by
  obtain ⟨x, s⟩ := p
  cases s
  · exact congrArg (Sigma.mk x.1) (neg_neg (he.frameAt x.2).orientation)
  · rfl

/-- A set of the cover is open exactly when its preimages under the sheets of all linear charts
are open. -/
theorem isOpen_iff (W : Set (orientationDoubleCover hV).1) :
    IsOpen W ↔
      ∀ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
        IsOpen (he.orientationSheet ⁻¹' W) := by
  exact isOpen_iSup_iff.trans (forall_congr' fun n => isOpen_iSup_iff.trans
    (forall_congr' fun e => isOpen_iSup_iff.trans (forall_congr' fun he => isOpen_coinduced)))

/-- The sheets of a linear chart are continuous. -/
theorem continuous_orientationSheet (he : IsLinearChart F V e) :
    Continuous (Y := (orientationDoubleCover hV).1) he.orientationSheet :=
  continuous_def.2 fun W hW => (isOpen_iff hV W).1 hW n e he

/-- The sheets of a linear chart are injective. -/
theorem orientationSheet_injective (he : IsLinearChart F V e) :
    Function.Injective he.orientationSheet := by
  rintro ⟨⟨x, hx⟩, s⟩ ⟨⟨y, hy⟩, t⟩ h
  obtain rfl : x = y := congrArg Sigma.fst h
  have h' : cond s (he.frameAt hx).orientation (-(he.frameAt hx).orientation) =
      cond t (he.frameAt hx).orientation (-(he.frameAt hx).orientation) :=
    eq_of_heq (Sigma.mk.inj h).2
  have hne := Module.Ray.ne_neg_self (he.frameAt hx).orientation
  cases s <;> cases t
  · rfl
  · exact absurd h'.symm hne
  · exact absurd h' hne
  · rfl

/-- Near a point of the overlap of two linear charts, the orientations of their frames agree at
all points or at none. -/
theorem eventually_orientation_frameAt_eq_iff (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : B} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    ∀ᶠ y in 𝓝 x, ∃ (hy : y ∈ e.baseSet) (hy' : y ∈ e'.baseSet),
      ((he.frameAt hy).orientation = (he'.frameAt hy').orientation ↔
        (he.frameAt hx).orientation = (he'.frameAt hx').orientation) := by
  have hopen : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
  filter_upwards [hopen.mem_nhds ⟨hx, hx'⟩,
    IsLinearChart.eventually_transitionSign_eq he he' ⟨hx, hx'⟩] with y hy hyt
  refine ⟨hy.1, hy.2, ?_⟩
  rw [IsLinearChart.transitionSign_of_mem he he' hy.1 hy.2,
    IsLinearChart.transitionSign_of_mem he he' hx hx'] at hyt
  rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos]
  have key : ∀ {a : ℝ}, a ≠ 0 → (0 < a ↔ Real.sign a = 1) := fun {a} ha => by
    rcases ha.lt_or_gt with h | h
    · rw [Real.sign_of_neg h]
      exact ⟨fun h' => absurd h' h.not_gt, fun h' => by norm_num at h'⟩
    · rw [Real.sign_of_pos h]
      exact ⟨fun _ => rfl, fun _ => h⟩
  rw [key ((he.frameAt hy.1).isUnit_det _).ne_zero, key ((he.frameAt hx).isUnit_det _).ne_zero,
    hyt]

/-- Near a point of the overlap of two linear charts, their sheets differ by a fixed exchange. -/
theorem eventually_orientationSheet_eq (he : IsLinearChart F V e) (he' : IsLinearChart F V e')
    {x : B} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) {s s' : Bool}
    (h : he'.orientationSheet (⟨x, hx'⟩, s') = he.orientationSheet (⟨x, hx⟩, s)) :
    ∀ᶠ y in 𝓝 x, ∃ (hy : y ∈ e.baseSet) (hy' : y ∈ e'.baseSet),
      he'.orientationSheet (⟨y, hy'⟩, s') = he.orientationSheet (⟨y, hy⟩, s) := by
  have h₀ : cond s' (he'.frameAt hx').orientation (-(he'.frameAt hx').orientation) =
      cond s (he.frameAt hx).orientation (-(he.frameAt hx).orientation) :=
    eq_of_heq (Sigma.mk.inj h).2
  have hne := Module.Ray.ne_neg_self (he.frameAt hx).orientation
  filter_upwards [eventually_orientation_frameAt_eq_iff he he' hx hx'] with y hy
  obtain ⟨hy, hy', hiff⟩ := hy
  refine ⟨hy, hy', congrArg (Sigma.mk y) ?_⟩
  show cond s' (he'.frameAt hy').orientation (-(he'.frameAt hy').orientation) =
    cond s (he.frameAt hy).orientation (-(he.frameAt hy).orientation)
  by_cases hs : s' = s
  · subst hs
    have h₁ : (he.frameAt hx).orientation = (he'.frameAt hx').orientation := by
      cases s'
      · exact (neg_injective h₀).symm
      · exact h₀.symm
    rw [hiff.2 h₁]
  · have h₁ : (he.frameAt hx).orientation ≠ (he'.frameAt hx').orientation := by
      intro h₁
      rw [← h₁] at h₀
      cases s' <;> cases s
      · exact hs rfl
      · exact hne h₀.symm
      · exact hne h₀
      · exact hs rfl
    have h₂ : (he.frameAt hy).orientation = -(he'.frameAt hy').orientation :=
      ((he'.frameAt hy').orientation_ne_iff_eq_neg _).1 fun h' => h₁ (hiff.1 h')
    cases s' <;> cases s
    · exact absurd rfl hs
    · exact h₂.symm
    · show (he'.frameAt hy').orientation = -(he.frameAt hy).orientation
      rw [h₂]
      exact (neg_neg (he'.frameAt hy').orientation).symm
    · exact absurd rfl hs

/-- An open set of the product of a subspace with a two-point space contains, with a point
`(x, s)`, the points `(y, s)` for all `y` near `x`. -/
theorem eventually_mem_of_isOpen {S : Set B} {U : Set (S × Bool)} (hU : IsOpen U) {x : B}
    (hx : x ∈ S) {s : Bool} (h : ((⟨x, hx⟩, s) : S × Bool) ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ S, ((⟨y, hy⟩, s) : S × Bool) ∈ U := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (hU.preimage (Continuous.prodMk_left s))
  have hxW : (⟨x, hx⟩ : S) ∈ Subtype.val ⁻¹' W := hWU ▸ h
  filter_upwards [hW.mem_nhds hxW] with y hy hy'
  have hyW : (⟨y, hy'⟩ : S) ∈ Subtype.val ⁻¹' W := hy
  rw [hWU] at hyW
  exact hyW

/-- The sheets of a linear chart are open maps. -/
theorem isOpenMap_orientationSheet (he : IsLinearChart F V e) :
    IsOpenMap (Y := (orientationDoubleCover hV).1) he.orientationSheet := by
  intro U hU
  refine (isOpen_iff hV _).2 fun n' e' he' => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨⟨x', hx'⟩, s'⟩ ⟨⟨⟨x, hx⟩, s⟩, hpU, hp⟩
  have hxx : x = x' := congrArg Sigma.fst hp
  subst hxx
  have hev := (eventually_orientationSheet_eq he he' hx hx' hp.symm).and
    (eventually_mem_of_isOpen hU hx hpU)
  have hcont : Continuous fun q : e'.baseSet × Bool => (q.1 : B) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : ∀ᶠ q : e'.baseSet × Bool in 𝓝 (⟨x, hx'⟩, s'), q.2 = s' :=
    (isOpen_discrete {s'}).preimage continuous_snd |>.mem_nhds rfl
  filter_upwards [hcont.continuousAt.eventually hev, h₂] with q hq hq₂
  obtain ⟨⟨y, hy'⟩, t⟩ := q
  obtain rfl : t = s' := hq₂
  obtain ⟨⟨hy, _, hyeq⟩, hyU⟩ := hq
  exact ⟨(⟨y, hy⟩, s), hyU hy, hyeq.symm⟩

/-- The projection of the cover is continuous. -/
theorem continuous_proj : Continuous (orientationDoubleCover hV).2.1 :=
  continuous_def.2 fun _ hU => (isOpen_iff hV _).2 fun _ _ _ =>
    hU.preimage (continuous_subtype_val.comp continuous_fst)

/-- The deck transformation is continuous. -/
theorem continuous_deck : Continuous (orientationDoubleCover hV).2.2.1 :=
  continuous_def.2 fun W hW => (isOpen_iff hV _).2 fun n e he => by
    have h : he.orientationSheet ⁻¹' ((orientationDoubleCover hV).2.2.1 ⁻¹' W) =
        (fun p : e.baseSet × Bool => (p.1, !p.2)) ⁻¹' (he.orientationSheet ⁻¹' W) := by
      ext p
      show (orientationDoubleCover hV).2.2.1 (he.orientationSheet p) ∈ W ↔ _
      rw [deck_orientationSheet]
      rfl
    have hc : Continuous fun p : e.baseSet × Bool => (p.1, !p.2) :=
      continuous_fst.prodMk
        ((continuous_of_discreteTopology (f := Bool.not)).comp continuous_snd)
    exact (congrArg IsOpen h).mpr (((isOpen_iff hV W).1 hW n e he).preimage hc)

/-- Every point of the cover over the base set of a linear chart lies on one of its two
sheets. -/
theorem exists_orientationSheet_eq (he : IsLinearChart F V e)
    (p : (orientationDoubleCover hV).1)
    (hp : (orientationDoubleCover hV).2.1 p ∈ e.baseSet) :
    ∃ s : Bool, he.orientationSheet (⟨(orientationDoubleCover hV).2.1 p, hp⟩, s) = p := by
  obtain ⟨x, o⟩ := p
  rcases (he.frameAt hp).orientation_eq_or_eq_neg o with h | h
  · exact ⟨true, congrArg (Sigma.mk x) h.symm⟩
  · exact ⟨false, congrArg (Sigma.mk x) h.symm⟩

/-- The two sheets of a linear chart, as a map onto the part of the cover over its base set. -/
noncomputable def sheetOver (he : IsLinearChart F V e) (p : e.baseSet × Bool) :
    (orientationDoubleCover hV).2.1 ⁻¹' e.baseSet :=
  ⟨he.orientationSheet p, p.1.2⟩

theorem sheetOver_bijective (he : IsLinearChart F V e) :
    Function.Bijective (sheetOver hV he) :=
  ⟨fun _ _ h => orientationSheet_injective he (congrArg Subtype.val h), fun p => by
    obtain ⟨s, hs⟩ := exists_orientationSheet_eq hV he p.1 p.2
    exact ⟨(⟨_, p.2⟩, s), Subtype.ext hs⟩⟩

theorem continuous_sheetOver (he : IsLinearChart F V e) : Continuous (sheetOver hV he) :=
  (continuous_orientationSheet hV he).subtype_mk _

theorem isOpenMap_sheetOver (he : IsLinearChart F V e) : IsOpenMap (sheetOver hV he) := by
  intro U hU
  have h : sheetOver hV he '' U = Subtype.val ⁻¹' (he.orientationSheet '' U) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      exact ⟨q, hq, Subtype.ext hqp⟩
  rw [h]
  exact (isOpenMap_orientationSheet hV he U hU).preimage continuous_subtype_val

/-- Over the base set of a linear chart the cover is the product of the base set with a
two-point space: the two sheets of the chart are a homeomorphism onto the part of the cover
over the base set. -/
noncomputable def sheetHomeomorph (he : IsLinearChart F V e) :
    e.baseSet × Bool ≃ₜ (orientationDoubleCover hV).2.1 ⁻¹' e.baseSet :=
  (Equiv.ofBijective _ (sheetOver_bijective hV he)).toHomeomorphOfContinuousOpen
    (continuous_sheetOver hV he) (isOpenMap_sheetOver hV he)

theorem sheetHomeomorph_apply (he : IsLinearChart F V e) (p : e.baseSet × Bool) :
    (sheetHomeomorph hV he p : (orientationDoubleCover hV).1) = he.orientationSheet p :=
  rfl

/-- Each point of the base set of a linear chart is evenly covered, with two sheets. -/
theorem isEvenlyCovered_proj (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) :
    IsEvenlyCovered (orientationDoubleCover hV).2.1 x Bool :=
  ⟨inferInstance, e.baseSet, hx, e.open_baseSet, e.open_baseSet.preimage (continuous_proj hV),
    (sheetHomeomorph hV he).symm, fun p => by
      have h := congrArg (fun q => (orientationDoubleCover hV).2.1 q.1)
        ((sheetHomeomorph hV he).apply_symm_apply p)
      exact h⟩

/-- The projection of the orientation double cover is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (orientationDoubleCover hV).2.1 := fun x => by
  obtain ⟨n, e, hx, he⟩ := hV x
  exact (isEvenlyCovered_proj hV he hx).to_isEvenlyCovered_preimage

/-- The cover is two-sheeted: every fibre has exactly two points. -/
theorem natCard_fiber (x : B) : Nat.card ((orientationDoubleCover hV).2.1 ⁻¹' {x}) = 2 := by
  obtain ⟨n, e, hx, he⟩ := hV x
  rw [← Nat.card_congr (isEvenlyCovered_proj hV he hx).fiberHomeomorph.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A family of orientations of the fibres over the base set of a linear chart, given by the
frame of the chart up to a sign, is a continuous section of the cover exactly when the sign is
locally constant. -/
theorem continuous_orientationSheet_comp_iff (he : IsLinearChart F V e) (s : e.baseSet → Bool) :
    Continuous (Y := (orientationDoubleCover hV).1) (fun x => he.orientationSheet (x, s x)) ↔
      Continuous s := by
  have hemb : IsOpenEmbedding (Y := (orientationDoubleCover hV).1) he.orientationSheet :=
    .of_continuous_injective_isOpenMap (continuous_orientationSheet hV he)
      (orientationSheet_injective he) (isOpenMap_orientationSheet hV he)
  have h := hemb.toIsInducing.continuous_iff (f := fun x : e.baseSet => (x, s x))
  exact h.symm.trans ⟨fun h => continuous_snd.comp h, fun h => continuous_id.prodMk h⟩

/-- If some linear chart is defined over the whole base, the cover is trivial: it is the product
of the base with a two-point space, and the deck transformation exchanges the two points. -/
theorem exists_homeomorph_prod_bool (he : IsLinearChart F V e) (h : e.baseSet = Set.univ) :
    ∃ H : (orientationDoubleCover hV).1 ≃ₜ B × Bool,
      (∀ p, (H p).1 = (orientationDoubleCover hV).2.1 p) ∧
        ∀ p, H ((orientationDoubleCover hV).2.2.1 p) = ((H p).1, !(H p).2) := by
  have hpre : (orientationDoubleCover hV).2.1 ⁻¹' e.baseSet = Set.univ := by
    rw [h, Set.preimage_univ]
  let H₁ : (orientationDoubleCover hV).1 ≃ₜ
      (orientationDoubleCover hV).2.1 ⁻¹' e.baseSet :=
    (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hpre.symm)
  let H₂ : e.baseSet × Bool ≃ₜ B × Bool :=
    ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ B)).prodCongr (Homeomorph.refl Bool)
  have key : ∀ q : e.baseSet × Bool,
      (H₁.trans ((sheetHomeomorph hV he).symm.trans H₂)) (he.orientationSheet q) =
        (q.1.1, q.2) := by
    intro q
    have h₁ : H₁ (he.orientationSheet q) = sheetHomeomorph hV he q := Subtype.ext rfl
    show H₂ ((sheetHomeomorph hV he).symm (H₁ (he.orientationSheet q))) = _
    rw [h₁, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨H₁.trans ((sheetHomeomorph hV he).symm.trans H₂), fun p => ?_, fun p => ?_⟩
  · obtain ⟨s, hs⟩ := exists_orientationSheet_eq hV he p (h ▸ Set.mem_univ _)
    rw [← hs, key]
    rfl
  · obtain ⟨s, hs⟩ := exists_orientationSheet_eq hV he p (h ▸ Set.mem_univ _)
    rw [← hs, deck_orientationSheet, key, key]

end Sheets

section Atlas

variable {B : Type u} [TopologicalSpace B] {F : Type w} {V : B → Type v}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  (hV : IsRealVectorBundle F V)

/-- The topology of the cover is determined by any atlas of linear charts: if the base sets of a
family of linear charts cover the base, a set of the cover is open as soon as its preimages
under the sheets of the charts of the family are open. -/
theorem isOpen_of_forall_isOpen_preimage {ι : Type*} (n : ι → ℕ)
    (e : ∀ i, Trivialization (Fin (n i) → ℝ) (π F V)) (he : ∀ i, IsLinearChart F V (e i))
    (hcover : ∀ x, ∃ i, x ∈ (e i).baseSet) (W : Set (orientationDoubleCover hV).1)
    (hW : ∀ i, IsOpen ((he i).orientationSheet ⁻¹' W)) : IsOpen W := by
  have h : W = ⋃ i, (he i).orientationSheet '' ((he i).orientationSheet ⁻¹' W) := by
    refine Set.Subset.antisymm (fun p hp => ?_) (Set.iUnion_subset fun i => ?_)
    · obtain ⟨i, hi⟩ := hcover ((orientationDoubleCover hV).2.1 p)
      obtain ⟨s, hs⟩ := exists_orientationSheet_eq hV (he i) p hi
      have hW' :
          (he i).orientationSheet (⟨(orientationDoubleCover hV).2.1 p, hi⟩, s) ∈ W := by
        rw [hs]
        exact hp
      exact Set.mem_iUnion.2 ⟨i, _, hW', hs⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hq
  rw [h]
  exact isOpen_iUnion fun i => isOpenMap_orientationSheet hV (he i) _ (hW i)

end Atlas

section Trivial

variable (B : Type u) [TopologicalSpace B] (n : ℕ)

/-- The chart of the trivial bundle with fibre `ℝⁿ` over the whole base is a linear chart. -/
theorem isLinearChart_trivial :
    IsLinearChart (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ))
      (Bundle.Trivial.trivialization B (Fin n → ℝ)) :=
  fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The trivial bundle with fibre `ℝⁿ` is a real vector bundle. -/
theorem isRealVectorBundle_trivial :
    IsRealVectorBundle (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ)) :=
  fun x => ⟨n, Bundle.Trivial.trivialization B (Fin n → ℝ), Set.mem_univ x,
    isLinearChart_trivial B n⟩

/-- The orientation double cover of a trivial bundle, of any rank `n` (also `n = 0`), is the
trivial double cover `B × Bool → B`, with the deck transformation exchanging the two sheets. -/
theorem trivial_exists_homeomorph_prod_bool :
    ∃ H : (orientationDoubleCover (isRealVectorBundle_trivial B n)).1 ≃ₜ B × Bool,
      (∀ p, (H p).1 = (orientationDoubleCover (isRealVectorBundle_trivial B n)).2.1 p) ∧
        ∀ p, H ((orientationDoubleCover (isRealVectorBundle_trivial B n)).2.2.1 p) =
          ((H p).1, !(H p).2) :=
  exists_homeomorph_prod_bool _ (isLinearChart_trivial B n) rfl

/-- The degree of the orientation double cover of the trivial bundle with fibre `ℝⁿ` is `n`. -/
theorem trivial_degree (x : B) :
    (orientationDoubleCover (isRealVectorBundle_trivial B n)).2.2.2 x = n :=
  degree_eq_of_mem_baseSet _ (isLinearChart_trivial B n) (Set.mem_univ x)

/-- Over the real line, the family of orientations of the fibres of the trivial line bundle that
is the orientation of the frame on the positive half-line and the opposite one elsewhere is not
a continuous section of the orientation double cover. -/
theorem not_continuous_flip :
    ¬Continuous (Y := (orientationDoubleCover (isRealVectorBundle_trivial ℝ 1)).1)
      fun x : ℝ => (isLinearChart_trivial ℝ 1).orientationSheet
        (⟨x, Set.mem_univ x⟩, decide (0 < x)) := by
  intro h
  have h₁ := (continuous_orientationSheet_comp_iff (isRealVectorBundle_trivial ℝ 1)
    (isLinearChart_trivial ℝ 1) fun x => decide (0 < x.1)).1 (h.comp continuous_subtype_val)
  have h₂ : Continuous fun x : ℝ => decide (0 < x) :=
    h₁.comp (continuous_id.subtype_mk fun x => Set.mem_univ x)
  have h₃ : IsClopen ((fun x : ℝ => decide (0 < x)) ⁻¹' {true}) :=
    (isClopen_discrete {true}).preimage h₂
  rcases isClopen_iff.1 h₃ with h₄ | h₄
  · have : (1 : ℝ) ∈ (fun x : ℝ => decide (0 < x)) ⁻¹' {true} := by simp
    rw [h₄] at this
    exact this
  · have : (-1 : ℝ) ∈ (fun x : ℝ => decide (0 < x)) ⁻¹' {true} := h₄ ▸ Set.mem_univ _
    simp at this
    linarith

end Trivial

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The orientation double cover `o(M) = o(TM)` of a manifold `M` is a covering of `M`. -/
theorem isCoveringMap_proj_tangentSpace :
    IsCoveringMap (orientationDoubleCover
      (isRealVectorBundle_of_vectorBundle E (TangentSpace I : M → Type _))).2.1 :=
  isCoveringMap_proj _

/-- The degree of the orientation double cover of a manifold is its dimension. -/
theorem degree_tangentSpace (x : M) :
    (orientationDoubleCover
      (isRealVectorBundle_of_vectorBundle E (TangentSpace I : M → Type _))).2.2.2 x =
        finrank ℝ E :=
  degree_eq_of_mem_baseSet _
    (isLinearChart_transFiberHomeomorph (trivializationAt E (TangentSpace I : M → Type _) x))
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x)

end Tangent

section Step

open OrientationLineBundleSanity

/-- The degree of the orientation double cover is not constant in general: for the bundle over
the discrete two-point space with fibre `ℝ` over `true` and zero over `false` it is `1` at
`true` and `0` at `false`. -/
theorem step_degree :
    (orientationDoubleCover isRealVectorBundle_step).2.2.2 true = 1 ∧
      (orientationDoubleCover isRealVectorBundle_step).2.2.2 false = 0 :=
  ⟨degree_eq_of_mem_baseSet _ (e := stepChartTrue)
      (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (x := true) rfl,
    degree_eq_of_mem_baseSet _ (e := stepChartFalse)
      (fun _ _ => ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩)
      (x := false) rfl⟩

/-- The cover of this bundle has four points, two over each point of the base. -/
theorem step_natCard_fiber (b : Bool) :
    Nat.card ((orientationDoubleCover isRealVectorBundle_step).2.1 ⁻¹' {b}) = 2 :=
  natCard_fiber _ b

end Step

end Bundle.OrientationDoubleCoverSanity
