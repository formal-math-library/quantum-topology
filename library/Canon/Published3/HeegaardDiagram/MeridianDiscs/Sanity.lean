/-
Tests for systems of meridian discs.
-/
import Canon.Lemmas.Links3.HeegaardDiagram.SolidTorusDisc
import Canon.Published3.HeegaardDiagram.MeridianDiscs
import Canon.Published3.Manifold3.AttachingCircles

/-!
# Tests for systems of meridian discs

In the solid torus `S¹ × D²` one meridian bounds a system of meridian discs: cut along its disc the
solid torus becomes a ball.  A longitude bounds no disc, and no curve at all is not enough.  A ball
needs no curve; with one curve it is cut into two balls.

The curves of a system are disjoint, and each bounds a disc as the curves of a Heegaard diagram do.
-/

noncomputable section

namespace Published3.HeegaardDiagram.MeridianDiscsSanity

open Set Metric Topology SolidTorusDisc

variable {M : Type*} [TopologicalSpace M] {H S : Set M} {n : ℕ} {c : Fin n → Set M}

/-- The curves of a system are disjoint. -/
theorem pairwise_disjoint (h : BoundMeridianDiscs H S c) :
    Pairwise (Function.onFun Disjoint c) := by
  obtain ⟨F, hF, -, hc, -⟩ := h
  intro i j hij
  rw [Function.onFun, hc i, hc j]
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  exact hij (hp.1.symm.trans ((congrArg Prod.fst (hF.injective (Subtype.ext he)).symm).trans hq.1))

/-- The middle point of the interval. -/
abbrev mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

/-- Every curve of a system bounds a disc embedded in the handlebody, which meets the surface in its
boundary. -/
theorem exists_disc (h : BoundMeridianDiscs H S c) (i : Fin n) :
    ∃ f : closedBall (0 : ℂ) 1 → M, IsEmbedding f ∧ range f ⊆ H ∧
      (∀ z, f z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧ f '' {z | ‖(z : ℂ)‖ = 1} = c i := by
  obtain ⟨F, hF, hS, hc, -⟩ := h
  refine ⟨fun z => F (i, z, mid), IsEmbedding.subtypeVal.comp (hF.comp ?_), ?_, fun z => hS _, ?_⟩
  · exact (isEmbedding_prodMkRight i).comp (isEmbedding_prodMkLeft mid)
  · rintro _ ⟨z, rfl⟩
    exact (F _).2
  · rw [hc i]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(i, z, mid), ⟨rfl, hz, rfl⟩, rfl⟩
    · rintro ⟨⟨_, z, t⟩, ⟨rfl, hz, ht⟩, rfl⟩
      exact ⟨z, hz, by rw [show t = mid from Subtype.ext ht]⟩

/-- The curves of a system with as many discs as the genus are attaching circles of the handlebody
if together they do not disconnect the surface. -/
theorem exists_isAttachingCircles (h : BoundMeridianDiscs H S c) (hS : S ⊆ H)
    (hH : ∃ e : H ≃ₜ Manifold3.handlebody n,
      ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n))
    (hconn : IsConnected (S \ ⋃ i, c i)) :
    ∃ γ : Fin n → Circle → M, (∀ i, range (γ i) = c i) ∧ IsAttachingCircles H S γ := by
  choose f hf hfH hfS hfc using exists_disc h
  let j : Circle → closedBall (0 : ℂ) 1 := fun w =>
    ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.codRestrict _ _
  have hr : ∀ i, range (f i ∘ j) = c i := fun i => by
    rw [← hfc i]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨j w, Circle.norm_coe w, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  refine ⟨fun i => f i ∘ j, hr, hS, hH, fun i => (hf i).comp hj, fun i => ?_, fun i k hik => ?_,
    fun i => ⟨f i, hf i, hfH i, hfS i, fun z w hzw => congrArg (f i) (Subtype.ext hzw)⟩, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact (hfS i _).2 (Circle.norm_coe w)
  · change Disjoint (range (f i ∘ j)) (range (f k ∘ j))
    rw [hr, hr]
    exact pairwise_disjoint h hik
  · simpa only [hr] using hconn

/-- A component of a part of the handlebody, as a subset of the handlebody. -/
theorem nonempty_homeomorph_iff {A : Set H} {x : H} (hx : x ∈ A) :
    Nonempty (connectedComponent (⟨x, hx⟩ : A) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      Nonempty (connectedComponentIn A x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [connectedComponentIn_eq_image hx]
  have e := IsEmbedding.subtypeVal.homeomorphImage (connectedComponent (⟨x, hx⟩ : A))
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Without curves the condition is that every component of the handlebody is a ball. -/
theorem boundMeridianDiscs_zero_iff {c : Fin 0 → Set M} : BoundMeridianDiscs H S c ↔
    ∀ x : H, Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have he : ∀ F : Fin 0 × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → H,
      (F '' {p | |(p.2.2 : ℝ)| < 1})ᶜ = univ := fun F => by
    rw [eq_empty_of_isEmpty {p : Fin 0 × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 | _}, image_empty,
      compl_empty]
  constructor
  · rintro ⟨F, -, -, -, h⟩ x
    have := (nonempty_homeomorph_iff _).1 (h ⟨x, he F ▸ mem_univ x⟩)
    rwa [he, connectedComponentIn_univ] at this
  · intro h
    refine ⟨fun p => p.1.elim0, .of_subsingleton _, fun p => p.1.elim0, fun i => i.elim0,
      fun ⟨x, hx⟩ => (nonempty_homeomorph_iff hx).2 ?_⟩
    rw [he, connectedComponentIn_univ]
    exact h x

/-- The solid cylinder `[-2, 2] × D²`, a ball. -/
abbrev cylinder : Set (ℝ × ℂ) := Icc (-2) 2 ×ˢ closedBall 0 1

/-- A ball is cut by a disc into two balls. -/
theorem cylinder_disc : BoundMeridianDiscs cylinder (frontier cylinder)
    fun _ : Fin 1 => {p | p.1 = 0 ∧ ‖p.2‖ = 1} := by
  let F : Fin 1 × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → cylinder := fun p =>
    ⟨(p.2.2, p.2.1), ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩, p.2.1.2⟩
  have hF : IsEmbedding F := by
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨i, z, t⟩ ⟨j, z', t'⟩ h
    have h1 := congrArg (fun p : cylinder => (p : ℝ × ℂ)) h
    exact Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Subtype.ext (congrArg Prod.snd h1)) (Subtype.ext (congrArg Prod.fst h1)))
  have hcompl : ∀ p : cylinder, p ∈ (F '' {p | |(p.2.2 : ℝ)| < 1})ᶜ ↔ 1 ≤ |(p : ℝ × ℂ).1| := by
    intro p
    rw [mem_compl_iff, ← not_lt, not_iff_not]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro h
      exact ⟨(0, ⟨_, p.2.2⟩, ⟨_, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩), h, rfl⟩
  have hfr : ∀ p ∈ cylinder, |p.1| ≤ 1 → (p ∈ frontier cylinder ↔ ‖p.2‖ = 1) := by
    intro p hp h1
    have hp2 : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.2
    rw [(isClosed_Icc.prod isClosed_closedBall).frontier_eq, interior_prod_eq, interior_Icc,
      interior_closedBall _ one_ne_zero, mem_sdiff, and_iff_right hp, mem_prod, not_and,
      mem_ball_zero_iff, not_lt]
    exact ⟨fun h => hp2.antisymm (h ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩),
      fun h _ => h.ge⟩
  refine ⟨F, hF, fun p => hfr _ (F p).2 (abs_le.2 p.2.2.2), fun i => ?_,
    fun ⟨x, hx⟩ => (nonempty_homeomorph_iff hx).2 ?_⟩
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(i, ⟨p.2, mem_closedBall_zero_iff.2 h2.le⟩, mid), ⟨rfl, h2, rfl⟩,
        Prod.ext h1.symm rfl⟩
    · rintro ⟨q, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨h2, h1⟩
  · obtain ⟨ε, hε, hx1⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ ε * (x : ℝ × ℂ).1 := by
      rcases le_abs.1 ((hcompl x).1 hx) with h | h
      exacts [⟨1, .inl rfl, by linarith⟩, ⟨-1, .inr rfl, by linarith⟩]
    have hε1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hmem : ∀ s ∈ Icc (1 : ℝ) 2, ε * s ∈ Icc (-2 : ℝ) 2 := fun s hs => by
      rcases hε with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
    let V : ↥(Icc (1 : ℝ) 2 ×ˢ closedBall (0 : ℂ) 1) → cylinder := fun p =>
      ⟨(ε * (p : ℝ × ℂ).1, (p : ℝ × ℂ).2), hmem _ p.2.1, p.2.2⟩
    have : CompactSpace ↥(Icc (1 : ℝ) 2 ×ˢ closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
    have : PreconnectedSpace ↥(Icc (1 : ℝ) 2 ×ˢ closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        ((convex_Icc _ _).prod (convex_closedBall _ _)).isPreconnected
    have hV : IsEmbedding V := by
      refine (Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_).isEmbedding
      have h1 := congrArg (fun p : cylinder => ε * (p : ℝ × ℂ).1) h
      have h2 := congrArg (fun p : cylinder => (p : ℝ × ℂ).2) h
      simp only [V, ← mul_assoc, hε1, one_mul] at h1
      exact Subtype.ext (Prod.ext h1 h2)
    have hr : range V = {p : cylinder | 1 ≤ ε * (p : ℝ × ℂ).1} := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        change 1 ≤ ε * (ε * (q : ℝ × ℂ).1)
        rw [← mul_assoc, hε1, one_mul]
        exact q.2.1.1
      · intro hp
        refine ⟨⟨(ε * (p : ℝ × ℂ).1, (p : ℝ × ℂ).2), ⟨hp, ?_⟩, p.2.2⟩,
          Subtype.ext (Prod.ext ?_ rfl)⟩
        · rcases hε with rfl | rfl <;> linarith [p.2.1.1, p.2.1.2]
        · change ε * (ε * _) = _
          rw [← mul_assoc, hε1, one_mul]
    have hcomp : connectedComponentIn (F '' {p | |(p.2.2 : ℝ)| < 1})ᶜ x = range V := by
      have habs : ∀ p : cylinder, |ε * (p : ℝ × ℂ).1| = |(p : ℝ × ℂ).1| := fun p => by
        rcases hε with rfl | rfl <;> simp
      refine Subset.antisymm (fun p hp => ?_) ((isPreconnected_range
        hV.continuous).subset_connectedComponentIn (hr.superset hx1) fun p hp => (hcompl p).2 ?_)
      · have h := (hcompl p).1 (connectedComponentIn_subset _ _ hp)
        rw [hr]
        refine (le_abs.1 (h.trans_eq (habs p).symm)).resolve_right fun h' => ?_
        obtain ⟨q, hq, hq0⟩ := isPreconnected_connectedComponentIn.intermediate_value
          hp (mem_connectedComponentIn hx)
          (show Continuous fun p : cylinder => ε * (p : ℝ × ℂ).1 by fun_prop).continuousOn
          (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
        have := (hcompl q).1 (connectedComponentIn_subset _ _ hq)
        rw [← habs, show ε * (q : ℝ × ℂ).1 = 0 from hq0, abs_zero] at this
        exact absurd this (by norm_num)
      · exact (le_abs_self _).trans' (hr.subset hp) |>.trans_eq (habs p)
    rw [hcomp]
    obtain ⟨e⟩ := nonempty_homeomorph_cylinder one_lt_two
    exact ⟨hV.toHomeomorph.symm.trans e⟩

/-- **A meridian of the solid torus** bounds a system of meridian discs: cut along its disc the
solid torus is a ball. -/
theorem solidTorus_meridian :
    BoundMeridianDiscs solidTorus SolidTorusDisc.boundary fun _ : Fin 1 => meridian := by
  refine ⟨fun p => thickDisc p.2, isEmbedding_thickDisc.comp
    (Homeomorph.uniqueProd (Fin 1) _).isEmbedding, fun p => Iff.rfl, fun i => ?_,
    nonempty_homeomorph_component ?_⟩
  · rw [← image_boundary]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(i, p), ⟨rfl, hp⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp.2, rfl⟩
  · refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.2, hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(0, p), hp, rfl⟩

/-- The solid torus is no ball, so no curve at all is not enough. -/
theorem not_solidTorus_zero (c : Fin 0 → Set (Circle × ℂ)) :
    ¬ BoundMeridianDiscs solidTorus SolidTorusDisc.boundary c := fun h =>
  not_isEmpty_iff.2 (boundMeridianDiscs_zero_iff.1 h ⟨(1, 0), by simp⟩)
    (isEmpty_homeomorph_component _)

/-- A longitude of the solid torus bounds no disc in it. -/
theorem not_solidTorus_longitude :
    ¬ BoundMeridianDiscs solidTorus SolidTorusDisc.boundary fun _ : Fin 1 => {p | p.2 = 1} := by
  intro h
  obtain ⟨f, hf, -, -, hfc⟩ := exists_disc h 0
  let γ : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun w =>
    ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩, by fun_prop⟩
  have hmem : ∀ w, (f (γ w)).2 = 1 := fun w =>
    (hfc.subset ⟨γ w, Circle.norm_coe w, rfl⟩ : f (γ w) ∈ {p : Circle × ℂ | p.2 = 1})
  have hbij : Function.Bijective fun w => (f (γ w)).1 := by
    refine ⟨fun w w' hw => ?_, fun v => ?_⟩
    · have := hf.injective (Prod.ext hw ((hmem w).trans (hmem w').symm))
      exact Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) this)
    · obtain ⟨z, hz, he⟩ := hfc.superset (show ((v, 1) : Circle × ℂ) ∈ {p | p.2 = 1} from rfl)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, congrArg Prod.fst he⟩
  have hcont := hf.continuous
  let e : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (show Continuous fun w => (f (γ w)).1 by fun_prop)
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  exact Circle.not_nullhomotopic_of_comp_eq_id γ ⟨fun z => e.symm (f z).1, by fun_prop⟩
    (fun w => e.symm_apply_apply w) ((id_nullhomotopic _).comp_left γ)

end Published3.HeegaardDiagram.MeridianDiscsSanity

end
