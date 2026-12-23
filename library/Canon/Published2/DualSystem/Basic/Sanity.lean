/-
Tests of subsets dual to an action on a tree.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Links2.DualSystem.Circle
import Canon.Lemmas.Links2.DualSystem.Surfaces
import Canon.Published2.DualSystem.Basic

/-!
# Subsets dual to an action on a tree: tests

* If a subset is dual to an action on a tree, then the covering transformations that map a connected
  part of the complement to itself fix a vertex (`exists_forall_smul_eq`), and those that map a
  connected part of the subset to itself fix the ends of an edge (`exists_adj_forall_smul_eq`).
* The empty set is dual to the actions with a fixed vertex (`isDual_empty_iff`).
* A point of the circle is dual to the actions on the line by translations in which a generator of
  the fundamental group moves each vertex to a neighbour, and to no other action by translations
  (`isDual_line_iff`).
* A set of isolated points together with their limit is not dual to an action, although its
  complement can be labelled (`not_isDual_harmonicSet`), and no set is dual to an action on a graph
  that is not connected (`not_isDual_bot`).
* In a 3-manifold the dual surfaces are those given by equivariant maps to the metric tree
  (`isDual_iff_isDualSurface`).
-/

noncomputable section

namespace Published2.DualSystem.BasicTests

open Filter Hyperbolic Set SimpleGraph Topology

universe u v w

section General

variable {X : Type u} [TopologicalSpace X] {U : UniversalCovering.{u, v} X} {V : Type w}
  [MulAction U.Γ V] {T : SimpleGraph V} {C : Set X}

omit [MulAction U.Γ V] in
/-- A covering transformation does not change the projection of a point. -/
theorem proj_smul (g : U.Γ) (x : U.E) : U.proj (g • x) = U.proj x :=
  congrArg U.homeomorph.symm (Quotient.sound ⟨g, rfl⟩)

omit [MulAction U.Γ V] in
/-- A label that is locally constant outside the preimage of `C` is constant on each connected set
that does not meet this preimage. -/
theorem label_eq {ℓ : U.E → V} (hℓ : ∀ x, U.proj x ∉ C → ∀ᶠ y in 𝓝 x, U.proj y ∉ C ∧ ℓ y = ℓ x)
    {A : Set U.E} (hA : IsPreconnected A) (hAC : ∀ x ∈ A, U.proj x ∉ C) {x y : U.E} (hx : x ∈ A)
    (hy : y ∈ A) : ℓ x = ℓ y := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  refine hA.constant (fun z hz => ContinuousAt.continuousWithinAt ?_) hx hy
  rw [ContinuousAt, nhds_discrete V, tendsto_pure]
  exact (hℓ z (hAC z hz)).mono fun _ h => h.2

/-- The covering transformations that map a connected part of the complement to itself fix a vertex
of the tree. -/
theorem exists_forall_smul_eq (h : IsDual U T C) {A : Set U.E} (hA : IsPreconnected A)
    (hne : A.Nonempty) (hAC : ∀ x ∈ A, U.proj x ∉ C) :
    ∃ a : V, ∀ g : U.Γ, (∃ x ∈ A, g • x ∈ A) → g • a = a := by
  obtain ⟨ℓ, h1, h2, -⟩ := h.exists_label
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨ℓ x₀, ?_⟩
  rintro g ⟨x, hx, hgx⟩
  rw [label_eq h2 hA hAC hx₀ hx, ← h1]
  exact label_eq h2 hA hAC hgx hx

/-- The covering transformations that map a connected part of the preimage of `C` to itself fix the
two ends of an edge of the tree. -/
theorem exists_adj_forall_smul_eq (h : IsDual U T C) {A : Set U.E} (hA : IsPreconnected A)
    (hne : A.Nonempty) (hAC : ∀ x ∈ A, U.proj x ∈ C) :
    ∃ a b : V, T.Adj a b ∧ ∀ g : U.Γ, (∃ x ∈ A, g • x ∈ A) → g • a = a ∧ g • b = b := by
  obtain ⟨ℓ, h1, -, h3⟩ := h.exists_label
  have _ : ContinuousConstSMul U.Γ U.E := U.isQuotientCoveringMap.toContinuousConstSMul
  -- the labels that occur near a point
  let e : U.E → Set V := fun x => {c | ∃ᶠ y in 𝓝[U.proj ⁻¹' Cᶜ] x, ℓ y = c}
  have he : ∀ {x a b}, map ℓ (𝓝[U.proj ⁻¹' Cᶜ] x) = 𝓟 {a, b} → e x = {a, b} := fun {x a b} hx => by
    ext c
    change (∃ᶠ y in 𝓝[U.proj ⁻¹' Cᶜ] x, ℓ y = c) ↔ _
    rw [← frequently_map (P := fun v => v = c), hx, frequently_principal]
    simp [eq_comm]
  have hconst : ∀ x ∈ A, ∀ y ∈ A, e x = e y := by
    let _ : TopologicalSpace (Set V) := ⊥
    have _ : DiscreteTopology (Set V) := ⟨rfl⟩
    refine fun x hx y hy => hA.constant (fun z hz => ?_) hx hy
    obtain ⟨a, b, hab, hz1⟩ := h3 z (hAC z hz)
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have h4 : ∀ᶠ y in 𝓝[U.proj ⁻¹' Cᶜ] z, ℓ y ∈ ({a, b} : Set V) := by
      rw [← eventually_map (P := fun v => v ∈ ({a, b} : Set V)), hz1]
      exact mem_principal_self _
    rw [eventually_nhdsWithin_iff] at h4
    refine (h4.eventually_nhds.filter_mono nhdsWithin_le_nhds).mp ?_
    filter_upwards [self_mem_nhdsWithin] with y hy h5
    obtain ⟨c, d, hcd, hy1⟩ := h3 y (hAC y hy)
    have h6 : ({c, d} : Set V) ⊆ {a, b} := by
      rw [← he hy1]
      intro v hv
      obtain ⟨w, hw1, hw2⟩ := (hv.and_eventually (eventually_nhdsWithin_iff.2 h5)).exists
      exact hw1 ▸ hw2
    rw [he hz1, he hy1]
    have h7 := h6 (Set.mem_insert c {d})
    have h8 := h6 (Set.mem_insert_of_mem c rfl)
    rcases h7 with rfl | rfl <;> rcases h8 with rfl | rfl
    · exact absurd rfl hcd.ne
    · rfl
    · exact Set.pair_comm _ _
    · exact absurd rfl hcd.ne
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a, b, hab, hx₁⟩ := h3 x₀ (hAC x₀ hx₀)
  refine ⟨a, b, hab, ?_⟩
  rintro g ⟨x, hx, hgx⟩
  have hmem : ∀ c ∈ ({a, b} : Set V), g • c ∈ ({a, b} : Set V) := fun c hc => by
    rw [← he hx₁, hconst x₀ hx₀ x hx] at hc
    rw [← he hx₁, hconst x₀ hx₀ _ hgx]
    have ht : Tendsto (g • ·) (𝓝[U.proj ⁻¹' Cᶜ] x) (𝓝[U.proj ⁻¹' Cᶜ] (g • x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const_smul g).tendsto x).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      rwa [Set.mem_preimage, proj_smul]
    refine ht.frequently (hc.mono fun y hy => ?_)
    rw [h1, hy]
  have h4 := hmem a (Set.mem_insert a {b})
  have h5 := hmem b (Set.mem_insert_of_mem a rfl)
  have h6 : g • a ≠ g • b := fun h7 => hab.ne (smul_left_cancel g h7)
  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
  · exact absurd (h4.trans h5.symm) h6
  · exact ⟨h4, h5⟩
  · exact absurd ⟨h4, h5⟩ (h.not_inverts g a b hab)
  · exact absurd (h4.trans h5.symm) h6

/-- The empty set is dual to an action exactly when the action has a fixed vertex. -/
theorem isDual_empty_iff (hT : T.IsTree)
    (hadj : ∀ (g : U.Γ) (a b : V), T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : U.Γ) (a b : V), T.Adj a b → ¬ (g • a = b ∧ g • b = a)) :
    IsDual U T ∅ ↔ ∃ a : V, ∀ g : U.Γ, g • a = a := by
  have := U.simplyConnectedSpace
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_forall_smul_eq h isPreconnected_univ ⟨U.basePoint, trivial⟩
      (fun x _ => id)
    exact ⟨a, fun g => ha g ⟨U.basePoint, trivial, trivial⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨hT, hadj, hinv, fun x hx => hx.elim, fun _ => a, fun g _ => (ha g).symm,
      fun x _ => by simp, fun x hx => hx.elim⟩

end General

/-! ### The circle -/

section Circle

/-- A point of the circle is dual to an action on the line in which a generator of the fundamental
group translates by `k` exactly when `k` is `1` or `-1`. -/
theorem isDual_line_iff (k : ℤ) :
    @IsDual _ _ line ℤ (translation k) (hasse ℤ) {0} ↔ k = 1 ∨ k = -1 := by
  constructor
  · intro h
    obtain ⟨ℓ, h1, h2, h3⟩ := @IsDual.exists_label _ _ line ℤ (translation k) (hasse ℤ) {0} h
    replace h1 : ∀ (m : ℤ) (t : ℝ), ℓ (m + t : ℝ) = k * m + ℓ t := fun m t =>
      h1 (show Multiplicative ℤ from Multiplicative.ofAdd m) t
    have h4 : ∀ t ∈ Ioo (0 : ℝ) 1, ℓ t = ℓ (1 / 2 : ℝ) := fun t ht =>
      @label_eq _ _ line ℤ {0} ℓ h2 (show Set ℝ from Ioo 0 1) (isPreconnected_Ioo (α := ℝ))
        (fun (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) => coe_ne_zero (n := 0) (by simpa using hs)) _ _ ht
        (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    have h5 : ∀ t ∈ Ioo (1 : ℝ) (1 + 1), ℓ t = k + ℓ (1 / 2 : ℝ) := fun t ht => by
      have h6 := h1 1 (t - 1)
      rwa [h4 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one, Int.cast_one,
        add_sub_cancel] at h6
    obtain ⟨a, b, hab, h6⟩ := h3 (1 : ℝ) ((coe_eq_zero_iff 1).2 ⟨1, by simp⟩)
    have h7 := map_nhdsWithin_eq (f := ℓ) (n := 1) (a := ℓ (1 / 2 : ℝ))
      (b := k + ℓ (1 / 2 : ℝ)) (by simpa using h4) (by simpa using h5)
    rw [Int.cast_one] at h7
    have h8 : ({a, b} : Set ℤ) = {ℓ (1 / 2 : ℝ), k + ℓ (1 / 2 : ℝ)} :=
      principal_eq_iff_eq.1 (h6.symm.trans h7)
    rw [hasse_int_adj] at hab
    rcases pair_eq_pair_iff.1 h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro hk
    refine @IsDual.mk _ _ line ℤ (translation k) (hasse ℤ) {0} isTree_hasse_int
      (fun m a b => hasse_int_adj_add _) ?_
      isLocallyBicollared_singleton ⟨fun t : ℝ => k * ⌊t⌋, fun m (t : ℝ) => ?_,
        fun (t : ℝ) ht => ?_, fun (t : ℝ) ht => ?_⟩
    · rintro m a b hab ⟨h1, h2⟩
      have h3 : k * Multiplicative.toAdd (show Multiplicative ℤ from m) + a = b := h1
      have h4 : k * Multiplicative.toAdd (show Multiplicative ℤ from m) + b = a := h2
      exact hab.ne (by linarith)
    · change k * ⌊((Multiplicative.toAdd (show Multiplicative ℤ from m) : ℤ) : ℝ) + t⌋ =
        k * _ + k * _
      rw [Int.floor_intCast_add, mul_add]
    · have h1 : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) := by
        refine ⟨(Int.floor_le t).lt_of_ne fun h => ht ?_, Int.lt_floor_add_one t⟩
        exact (coe_eq_zero_iff t).2 ⟨_, h⟩
      have h2 : Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) ∈ 𝓝 t := Ioo_mem_nhds h1.1 h1.2
      refine mem_of_superset h2 fun (s : ℝ) (hs : s ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1)) =>
        ⟨coe_ne_zero hs, ?_⟩
      change k * ⌊s⌋ = k * ⌊t⌋
      rw [Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]
    · obtain ⟨n, rfl⟩ := (coe_eq_zero_iff t).1 ht
      refine ⟨k * (n - 1), k * n, ?_, map_nhdsWithin_eq (fun s hs => ?_) fun s hs => ?_⟩
      · rw [hasse_int_adj]
        rcases hk with rfl | rfl <;> omega
      · rw [Int.floor_eq_iff.2 (show ((n - 1 : ℤ) : ℝ) ≤ s ∧ s < ((n - 1 : ℤ) : ℝ) + 1 by
          push_cast
          exact ⟨hs.1.le, by linarith [hs.2]⟩)]
      · rw [Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]

end Circle

/-! ### The line -/

section Line

/-- A locally bicollared subset of the line has no accumulation point in itself. -/
theorem not_isLocallyBicollared_of_tendsto {S : Set ℝ} {x : ℝ} (hx : x ∈ S) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ S) (hxu : ∀ n, x < u n) (hlim : Tendsto u atTop (𝓝 x)) :
    ¬ LocallyFlat.IsLocallyBicollared S := by
  intro h
  obtain ⟨U, hU, hxU, ⟨c⟩⟩ := h x hx
  have h1 : Continuous fun t : ℝ => c.toFun (⟨x, hx, hxU⟩, t) :=
    c.toFun.continuous.comp (Continuous.prodMk_right _)
  have h2 : Function.Injective fun t : ℝ => c.toFun (⟨x, hx, hxU⟩, t) := fun s t hst =>
    congrArg Prod.snd (c.isOpenEmbedding.injective hst)
  have h3 : c.toFun (⟨x, hx, hxU⟩, 0) = x := c.zero _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, x < c.toFun (⟨x, hx, hxU⟩, t) := by
    rcases h1.strictMono_of_inj h2 with h4 | h4
    · exact ⟨1, h3.symm.trans_lt (h4 one_pos)⟩
    · exact ⟨-1, h3.symm.trans_lt (h4 (neg_one_lt_zero (R := ℝ)))⟩
  obtain ⟨n, h4, h5⟩ := ((hlim.eventually (gt_mem_nhds ht)).and
    (hlim.eventually (hU.mem_nhds hxU))).exists
  obtain ⟨s, hs⟩ : ∃ s : ℝ, c.toFun (⟨x, hx, hxU⟩, s) = u n :=
    mem_range_of_exists_le_of_exists_ge h1 ⟨0, h3.le.trans (hxu n).le⟩ ⟨t, h4.le⟩
  have h6 : c.toFun (⟨u n, hu n, h5⟩, 0) = u n := c.zero _
  have h7 := congrArg (fun q => (q.1 : ℝ)) (c.isOpenEmbedding.injective (hs.trans h6.symm))
  exact (hxu n).ne h7

/-- The set of the numbers `1`, `1/2`, `1/3`, … with their limit is not dual to the action of the
trivial group on the tree with one edge. -/
theorem not_isDual_harmonicSet :
    ¬ @IsDual _ _ ownCovering Bool (trivialAction _ _) ⊤ harmonicSet := fun h =>
  not_isLocallyBicollared_of_tendsto (u := fun n : ℕ => ((n : ℝ) + 1)⁻¹) (Or.inl rfl)
    (fun n => Or.inr ⟨n, rfl⟩) (fun n => by positivity) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (@IsDual.isLocallyBicollared _ _ ownCovering Bool (trivialAction _ _) ⊤ harmonicSet h)

/-- The empty set is not dual to the action of the trivial group on two vertices without an edge. -/
theorem not_isDual_bot : ¬ @IsDual _ _ ownCovering Bool (trivialAction _ _) ⊥ ∅ := fun h =>
  not_subsingleton Bool (connected_bot_iff.1
    (@IsDual.isTree _ _ ownCovering Bool (trivialAction _ _) ⊥ ∅ h).connected).1

end Line

/-! ### Surfaces in a 3-manifold -/

section Surface

open Links.DualSystem

/-- In a connected 3-manifold a properly embedded two-sided surface is dual to an action, as a
subset of the space, exactly when it is a dual surface: the preimage of the midpoints of the edges
under an equivariant map to the metric tree. -/
theorem isDual_iff_isDualSurface {M V : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (U : UniversalCovering M) (e₀ : U.E)
    [MulAction U.Γ V] {T : SimpleGraph V} {S : Set M}
    {ρ : FundamentalGroup.Concat M (U.proj e₀) →* (T ≃g T)}
    (hρ : ∀ (g : U.Γ) (v : V), ρ (.op (loopClass U e₀ g)) v = g • v) (hT : T.IsTree)
    (hinv : ∀ (g : U.Γ) (a b : V), T.Adj a b → ¬ (g • a = b ∧ g • b = a))
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h2 : _root_.Manifold3.IsTwoSided S) :
    IsDual U T S ↔ Published.Manifold3.IsDualSurface T ρ S :=
  Links.DualSystem.isDual_iff_isDualSurface U e₀ hM hρ hT hinv hS h2

end Surface

end Published2.DualSystem.BasicTests

end
