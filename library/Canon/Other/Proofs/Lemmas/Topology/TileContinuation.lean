import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Continuation of stars of tiles

Let sets `A t` be given in a space, and for each point of a tile a set of tiles at that point, its
star, such that near the point the star covers the space and induces the stars of the nearby
points. A continuation along a map gives stars at the image points which locally induce each
other. If the space contracts along paths to a point, stars continue along these paths, and the
stars link all the tiles, then the space has only one star at each point: the tiles tile it.

## Main results

* `Canon.StarSystem.exists_global`
-/

noncomputable section

open Filter Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {T : Type*}

/-- The tiles at a point. -/
def tilesAt (A : T → Set X) (x : X) : Set T := {t | x ∈ A t}

/-- Stars for tiles `A`: for a point of a tile, a set of tiles there which near the point covers
the space and induces the stars of the nearby points. -/
structure StarSystem (A : T → Set X) where
  /-- The star at a point of a tile. -/
  star : X → T → Set T
  mem_star : ∀ {x t}, x ∈ A t → t ∈ star x t
  star_subset : ∀ {x t}, x ∈ A t → star x t ⊆ tilesAt A x
  star_eq : ∀ {x t t'}, x ∈ A t → t' ∈ star x t → star x t' = star x t
  eventually_exists : ∀ {x t}, x ∈ A t → ∀ᶠ y in 𝓝 x, ∃ t' ∈ star x t, y ∈ A t'
  eventually_star : ∀ {x t}, x ∈ A t → ∀ᶠ y in 𝓝 x, ∀ t' ∈ star x t, y ∈ A t' →
    star y t' = star x t ∩ tilesAt A y

namespace StarSystem

variable {A : T → Set X} (S : StarSystem A)

/-- A set of tiles is a star at a point. -/
def IsStar (x : X) (C : Set T) : Prop := ∃ t, x ∈ A t ∧ C = S.star x t

/-- Stars at the image points of a map on a set which locally induce each other. -/
def IsContinuation {Y : Type*} [TopologicalSpace Y] (f : Y → X) (σ : Y → Set T) (s : Set Y) :
    Prop :=
  ∀ a ∈ s, S.IsStar (f a) (σ a) ∧ ∀ᶠ b in 𝓝[s] a, σ b = σ a ∩ tilesAt A (f b)

variable {S} {x : X} {C C' : Set T} {Y : Type*} [TopologicalSpace Y]

/-- Each member of a star gives it back. -/
theorem IsStar.eq_star (h : S.IsStar x C) {t : T} (ht : t ∈ C) : C = S.star x t := by
  obtain ⟨u, hu, rfl⟩ := h
  exact (S.star_eq hu ht).symm

/-- The members of a star contain the point. -/
theorem IsStar.subset (h : S.IsStar x C) : C ⊆ tilesAt A x := by
  obtain ⟨u, hu, rfl⟩ := h
  exact S.star_subset hu

/-- A star has a member. -/
theorem IsStar.nonempty (h : S.IsStar x C) : C.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, S.mem_star hu⟩

/-- Two stars at a point with a common member are equal. -/
theorem IsStar.eq_of_mem (h : S.IsStar x C) (h' : S.IsStar x C') {t : T} (ht : t ∈ C)
    (ht' : t ∈ C') : C = C' :=
  (h.eq_star ht).trans (h'.eq_star ht').symm

/-- Near a point a star induces a star at each point, and continues. -/
theorem IsStar.exists_isContinuation (h : S.IsStar x C) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ S.IsContinuation id (fun y => C ∩ tilesAt A y) U := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ :=
    _root_.mem_nhds_iff.1 ((S.eventually_exists ht).and (S.eventually_star ht))
  refine ⟨U, hUo, hxU, fun y hy => ?_⟩
  obtain ⟨⟨t', ht', hyt'⟩, hstar⟩ := hU hy
  refine ⟨⟨t', hyt', (hstar t' ht' hyt').symm⟩, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (S.eventually_exists hyt'),
    nhdsWithin_le_nhds (S.eventually_star hyt'), self_mem_nhdsWithin] with z hz1 hz2 hzU
  obtain ⟨u, hu, hzu⟩ := hz1
  have h1 := hz2 u hu hzu
  rw [hstar t' ht' hyt'] at hu h1
  exact ((hU hzU).2 u hu.1 hzu).symm.trans h1

/-- Continuations compose with maps. -/
theorem IsContinuation.comp {Z : Type*} [TopologicalSpace Z] {f : Y → X} {σ : Y → Set T}
    {s : Set Y} (h : S.IsContinuation f σ s) {g : Z → Y} {s' : Set Z} (hg : ContinuousOn g s')
    (hs : MapsTo g s' s) : S.IsContinuation (f ∘ g) (σ ∘ g) s' := fun a ha =>
  ⟨(h _ (hs ha)).1, ((hg a ha).tendsto_nhdsWithin hs).eventually (h _ (hs ha)).2⟩

/-- Continuations restrict to smaller sets. -/
theorem IsContinuation.mono {f : Y → X} {σ : Y → Set T} {s s' : Set Y}
    (h : S.IsContinuation f σ s) (hs : s' ⊆ s) : S.IsContinuation f σ s' := fun a ha =>
  ⟨(h a (hs ha)).1, nhdsWithin_mono a hs (h a (hs ha)).2⟩

/-- Continuations on a connected set that agree at one point agree everywhere. -/
theorem IsContinuation.eqOn {f : Y → X} {σ σ' : Y → Set T} {s : Set Y}
    (h : S.IsContinuation f σ s) (h' : S.IsContinuation f σ' s) (hs : IsPreconnected s) {a : Y}
    (ha : a ∈ s) (he : σ a = σ' a) : EqOn σ σ' s := fun b hb => by
  classical
  by_contra hne
  have hconst : decide (σ a = σ' a) = decide (σ b = σ' b) := by
    refine hs.constant (f := fun c => decide (σ c = σ' c)) (fun c hc => ?_) ha hb
    refine continuousWithinAt_const.congr_of_eventuallyEq
      (f := fun _ => decide (σ c = σ' c)) ?_ rfl
    filter_upwards [(h c hc).2, (h' c hc).2, self_mem_nhdsWithin] with d hd hd' hds
    by_cases hc' : σ c = σ' c
    · simp [hd, hd', hc']
    · have hne' : σ d ≠ σ' d := fun e => by
        obtain ⟨t, ht⟩ := (h d hds).1.nonempty
        have h1 : t ∈ σ c := (hd ▸ ht : t ∈ σ c ∩ _).1
        have h2 : t ∈ σ' c := (hd' ▸ e ▸ ht : t ∈ σ' c ∩ _).1
        exact hc' ((h c hc).1.eq_of_mem (h' c hc).1 h1 h2)
      simp [hc', hne']
  simp [he, hne] at hconst

/-- If stars continue along paths from one point to every point, which depend continuously on the
end, and the stars link all tiles, then there is one star at every point, it contains all the
tiles there, and it is locally induced. -/
theorem exists_global (hconn : ∀ t, IsPreconnected (A t))
    (hlink : ∀ t t', Relation.EqvGen (fun t t' => ∃ x, x ∈ A t ∧ t' ∈ S.star x t) t t')
    {x₀ : X} {t₀ : T} (ht₀ : x₀ ∈ A t₀) (γ : X → ℝ → X) (hγ : Continuous ↿γ)
    (h0 : ∀ y, γ y 0 = x₀) (h1 : ∀ y, γ y 1 = y)
    (hx₀ : ∀ r, γ x₀ r = x₀)
    (hlift : ∀ y, ∃ σ, S.IsContinuation (γ y) σ (Icc 0 1) ∧ σ 0 = S.star x₀ t₀) :
    ∃ G : X → Set T, S.IsContinuation id G univ ∧ ∀ x, G x = tilesAt A x := by
  classical
  choose σ hσ hσ0 using hlift
  set G : X → Set T := fun y => σ y 1 with hG
  have hcont : S.IsContinuation id G univ := by
    intro y _
    refine ⟨by simpa [G, h1] using (hσ y 1 (right_mem_Icc.2 zero_le_one)).1, ?_⟩
    rw [nhdsWithin_univ]
    set E : ℝ → Prop := fun s =>
      ∀ᶠ y' in 𝓝 y, σ y' s = σ y s ∩ tilesAt A (γ y' s) with hE
    suffices E 1 by
      filter_upwards [this] with y' hy'
      simpa [G, h1] using hy'
    have hE0 : E 0 := Eventually.of_forall fun y' => by
      rw [hσ0, hσ0, h0, inter_eq_left.2 (S.star_subset ht₀)]
    have hconst : decide (E 0) = decide (E 1) := by
      refine isPreconnected_Icc.constant (f := fun s => decide (E s)) (fun s hs => ?_)
        (left_mem_Icc.2 (zero_le_one' ℝ)) (right_mem_Icc.2 zero_le_one)
      refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => decide (E s)) ?_ rfl
      obtain ⟨U, hUo, hxU, hU⟩ := (hσ y s hs).1.exists_isContinuation
      obtain ⟨V, J, hV, hJ, hyV, hsJ, hVJ⟩ := isOpen_prod_iff.1 (hUo.preimage hγ) y s hxU
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ s hsJ
      set K := Icc (0 : ℝ) 1 ∩ Metric.ball s δ with hK
      have hKc : IsPreconnected K :=
        (((convex_Icc 0 1).inter (Real.ball_eq_Ioo s δ ▸ convex_Ioo _ _)) :
          Convex ℝ K).isPreconnected
      have hmodel : ∀ y' ∈ V,
          S.IsContinuation (γ y') (fun r => σ y s ∩ tilesAt A (γ y' r)) K := fun y' hy' =>
        hU.comp (g := γ y') (hγ.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun r hr => hVJ (mk_mem_prod hy' (hball hr.2))
      have hsK : s ∈ K := ⟨hs, Metric.mem_ball_self hδ⟩
      have hy : EqOn (σ y) (fun r => σ y s ∩ tilesAt A (γ y r)) K :=
        ((hσ y).mono inter_subset_left).eqOn (hmodel y hyV) hKc hsK
          (inter_eq_left.2 (hσ y s hs).1.subset).symm
      have hshift : ∀ r ∈ K, ∀ᶠ y' in 𝓝 y,
          σ y s ∩ tilesAt A (γ y' r) = σ y r ∩ tilesAt A (γ y' r) := fun r hr => by
        have hr' : γ y r ∈ U := hVJ (mk_mem_prod hyV (hball hr.2))
        have h := (hU _ hr').2
        rw [hUo.nhdsWithin_eq hr'] at h
        rw [hy hr]
        exact (hγ.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually h
      have hmove : ∀ r ∈ K, ∀ r' ∈ K, E r → E r' := fun r hr r' hr' hEr => by
        filter_upwards [hEr, hshift r hr, hshift r' hr', hV.mem_nhds hyV] with y' h2 h3 h4 hy'
        rw [← h4]
        exact ((hσ y').mono inter_subset_left).eqOn (hmodel y' hy') hKc hr
          (h2.trans h3.symm) hr'
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)] with r hr hr'
      exact decide_eq_decide.2 ⟨hmove r ⟨hr, hr'⟩ s hsK, hmove s hsK r ⟨hr, hr'⟩⟩
    simpa [hE0] using hconst
  refine ⟨G, hcont, fun x => subset_antisymm (hcont x trivial).1.subset fun t ht => ?_⟩
  have hstep : ∀ t, (∃ z ∈ A t, t ∈ G z) → ∀ x ∈ A t, t ∈ G x := by
    rintro t ⟨z, hz, hzG⟩ x hx
    have hconst : decide (t ∈ G z) = decide (t ∈ G x) := by
      refine (hconn t).constant (f := fun w => decide (t ∈ G w)) (fun w hw => ?_) hz hx
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (f := fun _ => decide (t ∈ G w)) ?_ rfl
      have h := (hcont w trivial).2
      rw [nhdsWithin_univ] at h
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with r hr hrt
      simp [hr, tilesAt, hrt]
    simpa [hzG] using hconst
  have hzero : t₀ ∈ G x₀ := by
    have hloop : S.IsContinuation (γ x₀) (fun _ => S.star x₀ t₀) (Icc 0 1) := fun r _ => by
      refine ⟨⟨t₀, by rwa [hx₀], by rw [hx₀]⟩, Eventually.of_forall fun r' => ?_⟩
      rw [hx₀, inter_eq_left.2 (S.star_subset ht₀)]
    show t₀ ∈ σ x₀ 1
    rw [(hσ x₀).eqOn hloop isPreconnected_Icc (left_mem_Icc.2 zero_le_one) (hσ0 x₀)
      (right_mem_Icc.2 zero_le_one)]
    exact S.mem_star ht₀
  suffices hall : ∀ u, (∀ z ∈ A t₀, t₀ ∈ G z) ↔ ∀ z ∈ A u, u ∈ G z from
    (hall t).1 (hstep t₀ ⟨x₀, ht₀, hzero⟩) x ht
  intro u
  have hiff : ∀ a b, Relation.EqvGen (fun t t' => ∃ x, x ∈ A t ∧ t' ∈ S.star x t) a b →
      ((∀ z ∈ A a, a ∈ G z) ↔ ∀ z ∈ A b, b ∈ G z) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨w, hwa, hwb⟩ := h
      have hwb' := S.star_subset hwa hwb
      constructor
      · refine fun ha => hstep b ⟨w, hwb', ?_⟩
        rw [(hcont w trivial).1.eq_star (ha w hwa)]
        exact hwb
      · refine fun hb => hstep a ⟨w, hwa, ?_⟩
        rw [(hcont w trivial).1.eq_star (hb w hwb'), id_eq, S.star_eq hwa hwb]
        exact S.mem_star hwa
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact hiff t₀ u (hlink t₀ u)

end StarSystem

end Canon

end
