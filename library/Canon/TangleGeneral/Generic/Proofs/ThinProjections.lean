import Canon.CobordismLow.Structured.Proofs.Generic.Thinning

/-!
# Generic cones with thin projections to the positions

For a generic apex all points of a cone of small moves put a submanifold in thin position, and
moreover in every fibre over a time each position coordinate takes values with empty interior, so
that grids in the positions separate the points of a fibre.  Both properties follow from the
absence of overdetermined incidences at rational levels.

The density theorem adds the thin projections to `exists_dense_isThinImage` of
`CobordismLow.Structured.Proofs.Generic.Incidence`, whose proof it follows.

## Main definitions

* `TangleGeneral.Generic.IsSpatiallyThinImage`: thin position with thin projections.

## Main results

* `TangleGeneral.Generic.exists_dense_isSpatiallyThinImage`: generic cones are spatially thin.
* `TangleGeneral.Generic.interior_position_moveFamily`: moved members have thin projections.
-/

open Set Module CobordismLow
open Canon Canon.Bordism CobordismLow.Generic
open scoped ContDiff Topology

namespace TangleGeneral.Generic

variable {N n : ℕ}

/-- The image of `X` under `x ↦ x + f x` is thin, and in each fibre over a time each position
coordinate takes values with empty interior. -/
structure IsSpatiallyThinImage (X : Set ((Fin N → ℝ) × (Fin n → ℝ)))
    (f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)) : Prop
    extends IsThinImage X f where
  /-- No position coordinate covers an interval on a fibre over a time. -/
  interior_position : ∀ (k : Fin N) (y : Fin n → ℝ),
    interior ((fun e : (Fin N → ℝ) × (Fin n → ℝ) => e.1 k) ''
      {e | e ∈ (fun x => x + f x) '' X ∧ e.2 = y}) = ∅

/-- **Generic cones are spatially thin.** There is a finite-dimensional space of smooth
perturbations such that for every submanifold of dimension `n` and every smooth family of at most
`l` parameters the apices of the cones on it all of whose points move the submanifold to spatially
thin position are dense. -/
theorem exists_dense_isSpatiallyThinImage (N n l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) →
        ((Fin N → ℝ) × (Fin n → ℝ))),
      ContDiff ℝ ∞ (fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2) ∧
      ∀ X : Set ((Fin N → ℝ) × (Fin n → ℝ)), Canon.IsSubmanifold n X → ∀ (J : Type) [Fintype J],
        Fintype.card J ≤ l → ∀ g : (J → ℝ) → Fin K → ℝ, ContDiff ℝ 1 g →
          Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
            IsSpatiallyThinImage X (ev (θ • p + (1 - θ) • g w))} := by
  obtain ⟨K₀, ev₀, hev₀, hjets₀⟩ :=
    exists_finite_jets_surjective ((Fin N → ℝ) × (Fin n → ℝ)) ((Fin N → ℝ) × (Fin n → ℝ))
      (n + l + 2)
  let π : (Fin (K₀ + 1) → ℝ) →ₗ[ℝ] Fin K₀ → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
  have hev : ContDiff ℝ ∞ fun z : (Fin (K₀ + 1) → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) =>
      ev₀.comp π z.1 z.2 :=
    hev₀.comp (f := fun z : (Fin (K₀ + 1) → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => (π z.1, z.2))
      (((LinearMap.toContinuousLinearMap π).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨K₀ + 1, ev₀.comp π, hev, fun X hX J _ hJ g hg => ?_⟩
  have hjets : ∀ x : Fin (n + l + 2) → ((Fin N → ℝ) × (Fin n → ℝ)), Function.Injective x →
      ∀ (v : Fin (n + l + 2) → (Fin N → ℝ) × (Fin n → ℝ))
        (T : Fin (n + l + 2) → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ))),
      ∃ p, ∀ a, ev₀.comp π p (x a) = v a ∧ HasFDerivAt (ev₀.comp π p) (T a) (x a) := by
    intro x hx v T
    obtain ⟨p, hp⟩ := hjets₀ x hx v T
    refine ⟨Fin.snoc p 0, fun a => ?_⟩
    rw [LinearMap.comp_apply, show π (Fin.snoc p 0) = p from
      funext fun j => by simp [π, LinearMap.funLeft]]
    exact hp a
  choose c hc using hX
  obtain ⟨u, hu, hucover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (c x.1 x.2).source) fun x => (c x.1 x.2).isOpen_source
  have : Countable u := hu.to_subtype
  let C : u → Canon.SubmanifoldChart n X := fun x => c x.1.1 x.1.2
  have hcov : ∀ x ∈ X, ∃ (ι : u) (v : Fin n → ℝ), v ∈ (C ι).domain ∧ (C ι).param v = x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ :=
      mem_iUnion₂.1 (hucover ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hc x hx⟩ : x ∈ ⋃ i ∈ u, (c i.1 i.2).source)
    exact ⟨⟨i, hi⟩, _, (C ⟨i, hi⟩).coord_mem x hxi, (C ⟨i, hi⟩).param_coord x ⟨hx, hxi⟩⟩
  have hL : n + Fintype.card J + 2 ≤ n + l + 2 := by omega
  have hbad := max_lt
    (Incidence.dimH_fibre_incidence_lt hev hL K₀.succ_pos hjets hg C)
    (Incidence.dimH_critical_incidence_lt hev hL K₀.succ_pos hjets hg C)
  rw [← dimH_union] at hbad
  refine (dense_compl_of_dimH_lt_finrank (hbad.trans_eq (by simp))).mono fun p hp w θ hθ => ?_
  rw [mem_compl_iff, mem_union, not_or] at hp
  obtain ⟨hfib, hcrit⟩ := hp
  set f := ev₀.comp π (θ • p + (1 - θ) • g w) with hf
  -- an interval of values of a position on a fibre gives an incidence
  have hpos : ∀ (k : Fin N) (y : Fin n → ℝ), interior ((fun e : (Fin N → ℝ) × (Fin n → ℝ) =>
      e.1 k) '' {e | e ∈ (fun x => x + f x) '' X ∧ e.2 = y}) = ∅ := fun k y => by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨r, hr⟩ :=
      Incidence.exists_injective_rat_Ioo (n + l + 2) (by linarith : z - ε < z + ε)
    have hpts : ∀ a, ∃ ι : u, ∃ v ∈ (C ι).domain,
        ((C ι).param v + f ((C ι).param v)).2 = y ∧
          ((C ι).param v + f ((C ι).param v)).1 k = (r.1 a : ℝ) := fun a => by
      obtain ⟨e, ⟨⟨x, hx, rfl⟩, hy⟩, he⟩ := hball (by
        rw [Real.ball_eq_Ioo]; exact hr a : (r.1 a : ℝ) ∈ Metric.ball z ε)
      obtain ⟨ι, v, hv, rfl⟩ := hcov x hx
      exact ⟨ι, v, hv, hy, he⟩
    choose κ v hv hy he using hpts
    exact hfib ⟨k, κ, r, y, w, θ, v, hθ.1.ne', hv, fun a => ⟨hy a, he a⟩⟩
  refine ⟨⟨fun y t ht htc a ha b hb => ?_, fun i y => ?_⟩, hpos⟩
  · by_contra hab
    obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ b.1 k := by
      by_contra h
      push Not at h
      exact hab (Prod.ext (funext h) ((ht ha).2.trans (ht hb).2.symm))
    have him := (htc.image (fun e : (Fin N → ℝ) × (Fin n → ℝ) => e.1 k)
      (by fun_prop)).ordConnected.uIcc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    exact (nonempty_Ioo.2 (min_lt_max.2 hk)).ne_empty (subset_empty_iff.1 (hpos k y ▸
      interior_maximal ((Ioo_subset_Icc_self.trans him).trans (image_mono ht)) isOpen_Ioo))
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨r, hr⟩ :=
      Incidence.exists_injective_rat_Ioo (n + l + 2) (by linarith : z - ε < z + ε)
    have hcrit' : ∀ a, ∃ (ι : u) (v : Fin n → ℝ), v ∈ (C ι).domain ∧
        ∃ k : {k : Fin n // i ≤ k}, ∃ lam : {j : Fin n // i ≤ j} → ℝ, lam k = 1 ∧
          ((C ι).param v + f ((C ι).param v)).2 i = (r.1 a : ℝ) ∧
          (∀ j, i < j → ((C ι).param v + f ((C ι).param v)).2 j = y j) ∧
          ∀ m : Fin n → ℝ, ∑ j, lam j * (fderiv ℝ (C ι).param v m +
            fderiv ℝ f ((C ι).param v) (fderiv ℝ (C ι).param v m)).2 j.1 = 0 := fun a => by
      obtain ⟨x, ⟨hxX, hxy, w', hw'⟩, hxa⟩ := hball (by
        rw [Real.ball_eq_Ioo]; exact hr a : (r.1 a : ℝ) ∈ Metric.ball z ε)
      obtain ⟨ι, v, hv, rfl⟩ := hcov x hxX
      obtain ⟨k, lam, hk, hd⟩ := Incidence.exists_normalised_functional hv ⟨w', hw'⟩
      exact ⟨ι, v, hv, k, lam, hk, hxa, hxy, hd⟩
    choose κ v hv k lam hlam hi hy hd using hcrit'
    exact hcrit ⟨i, k, κ, r, y, w, θ, v, lam, hθ.1.ne', hv, hlam, fun a => ⟨hi a, hy a, hd a⟩⟩

variable {m : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}

/-- A moved member has thin projections to the positions over a window where the move is a
spatially thin perturbation. -/
theorem interior_position_moveFamily {θ : BordismFamily n m k b.len}
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits θ) (s : TopologicalSimplex b.len)
    {lo hi : Fin n → ℝ} {f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
    (hwin : ∀ x, inclPoint N (x, s) ∈ θ.total → (x + F.change (x, s)).2 ∈ Icc lo hi →
      ∀ᶠ y in 𝓝 x, F.change (y, s) = f y)
    (hthin : IsSpatiallyThinImage {x | inclPoint N (x, s) ∈ θ.total} f) (j : Fin N)
    (y : Fin n → ℝ) :
    interior ((fun e : Bordism.Ambient n => (projLinear n N e).1 j) ''
      {e | e ∈ CobordismLow.Generic.memberOver h.moveFamily s lo hi ∧ e.2 = y}) = ∅ := by
  refine subset_empty_iff.1 ((interior_mono ?_).trans (hthin.interior_position j y).le)
  rintro _ ⟨e, ⟨⟨he, hwe⟩, hey⟩, rfl⟩
  rw [h.total_moveFamily] at he
  obtain ⟨p, hp, hpe⟩ := he
  obtain ⟨⟨x, s'⟩, rfl⟩ := exists_inclPoint (h.chart.zero p hp)
  have hpe' := hpe
  rw [F.apply_inclPoint, inclPoint_eq] at hpe'
  have h1 : inclLinear n N (F.chartMap (x, s')) = e := congrArg Prod.fst hpe'
  obtain rfl : s' = s := congrArg Prod.snd hpe'
  have h2 : inclLinear n N (x + f x) = e := by
    rw [← h1] at hwe ⊢
    exact congrArg (fun v => inclLinear n N (x + v)) (hwin x hp hwe).self_of_nhds.symm
  subst h2
  exact ⟨x + f x, ⟨mem_image_of_mem _ hp, hey⟩, by simp [projLinear_inclLinear]⟩

end TangleGeneral.Generic
