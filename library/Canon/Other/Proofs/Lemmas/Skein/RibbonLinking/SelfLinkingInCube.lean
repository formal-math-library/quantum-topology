import Canon.Other.Proofs.Lemmas.Knot.Crossing.Value
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.CubeCrossings
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.CubeCut
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.CubeSplit
import Mathlib.Analysis.Complex.Tietze

/-!
# The self-linking of graphs that agree with drawings in a cube

Graphs that are one picture outside a cube and drawings of diagrams inside it have self-linkings
that differ as the exponents of the diagrams.

## Main statements

* `Canon.Skein.RibbonLinking.exists_selfLinking_agrees`.
-/

noncomputable section

open Set Filter CategoryTheory
open scoped Manifold Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking

universe v u

variable {V' : Type u} [Category.{v} V'] [MonoidalCategory V'] [RightRigidCategory V']
  {deg : V' → ℤ} {φ : ChainLinking.V → ChainLinking.V}
  {K : RibbonPicture V' (CouponColour V') (𝓡 3) ChainLinking.V}
  {P P' : SpacePicture V' (CouponColour V')}
  {T S : ClosedEmbeddedRibbonGraph V' (CouponColour V') (𝓡 3) ChainLinking.V}

/-- A graph that agrees with a drawing splits at the cube into a part whose integrals are those
along the graph outside and a part whose pairing is that of the crossings. -/
lemma exists_split {c : ℝ}
    (hc : ∀ (o : Bool) (ε m : ℝ) (U O : ℝ → ChainLinking.V), 0 < ε →
      IsCrossingPair o ε m U O →
      crossPairing ε (Finsupp.single U 1) (Finsupp.single O 1) = bif o then c else -c)
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) {s t : List (TangleEnd V')}
    {d : SlicedTangle V' (CouponColour V') s t} (hd : IsDrawing P d)
    (hT : GraphAgreesWith φ K P T) :
    ∃ X : CubeSplit φ deg K P T,
      (∀ F : ChainLinking.V → ChainLinking.V →L[ℝ] ℝ, Continuous F →
        flux F X.outer = outerFlux T.1 deg (φ '' closedBox) F + flux F (outerSpokes deg K)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), crossPairing ε X.inner X.inner =
        c * ((d.slices.map (sliceExponent deg)).sum : ℤ) := by
  classical
  obtain ⟨L, hL, hLp, hall, hsum⟩ := exists_crossings deg hd.2.1
  let r : CrossingPoint V' → ℝ := fun k =>
    if hk : k ∈ L then (hL k hk).sides.choose else 1
  have hr : ∀ k, ∀ hk : k ∈ L, r k = (hL k hk).sides.choose := fun k hk => dif_pos hk
  have hne : ∀ k ∈ L, ∀ l ∈ L, k.under.framed.proj 1 = l.under.framed.proj 1 → k = l :=
    fun k hk l hl e => by_contra fun h =>
      haveI : Std.Symm fun k k' : CrossingPoint V' =>
        k.under.framed.proj 1 ≠ k'.under.framed.proj 1 := ⟨fun _ _ => Ne.symm⟩
      hLp.forall hk hl h e
  have hnd : L.Nodup := hLp.imp fun h e => h (by rw [e])
  obtain ⟨ι, hι, m, β, O, u, o, hO, hOsub, hβ, hβsub, hflux, hout, harc, honly, hinj⟩ :=
    exists_cut hφ deg hd hT L.toFinset r (fun k hk => by
      rw [List.mem_toFinset] at hk
      exact ⟨hL k hk, hr k hk ▸ (hL k hk).sides.choose_spec.1⟩) fun k hk l hl =>
      hne k (List.mem_toFinset.1 hk) l (List.mem_toFinset.1 hl)
  have hsmooth : IsSmooth (family m β) := isSmooth_family fun i => hβ i (β i) (by simp)
  refine ⟨⟨O, family m β, hO, hsmooth, hOsub,
    (points_family_subset m β).trans (iUnion_subset fun i => (hβsub i).1),
    (image_mono (points_family_subset m β)).trans (by
      rw [image_iUnion]
      exact iUnion_subset fun i => (hβsub i).2),
    hflux, ⟨s, t, d, hd⟩, hT⟩, hout, ?_⟩
  have key := eventually_crossPairing_eq (P := P) hc (fun z hz => (hd.1 z hz).2.2) L.toFinset r
    (fun k hk => ⟨(hL k (List.mem_toFinset.1 hk)).shadow.1,
      (hL k (List.mem_toFinset.1 hk)).shadow.2, (hL k (List.mem_toFinset.1 hk)).depth⟩)
    (fun k hk => by
      rw [List.mem_toFinset] at hk
      rw [hr k hk]
      exact (hL k hk).sides.choose_spec.2)
    (fun p hp q hq h0 h1 h2 => by
      obtain ⟨k, hk, e⟩ := hall p hp q hq (abs_le.1 (hd.1 p hp).2.1) h0 h1 h2
      exact ⟨k, List.mem_toFinset.2 hk, e⟩)
    m β hβ (fun i => (hβsub i).1) u o (fun k => (harc k).1) (fun k => (harc k).2.1) honly hinj
  filter_upwards [key] with ε hε
  rw [hε, ← hsum, ← List.sum_toFinset _ hnd, ← Finset.sum_coe_sort L.toFinset]
  simp only [fun k => (harc k).2.2.1, fun k => (harc k).2.2.2]

/-- The parts outside of two split graphs have the same integrals. -/
lemma sameFlux_outer (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    {X : CubeSplit φ deg K P T} {Y : CubeSplit φ deg K P' S}
    (hX : ∀ F : ChainLinking.V → ChainLinking.V →L[ℝ] ℝ, Continuous F →
      flux F X.outer = outerFlux T.1 deg (φ '' closedBox) F + flux F (outerSpokes deg K))
    (hY : ∀ F : ChainLinking.V → ChainLinking.V →L[ℝ] ℝ, Continuous F →
      flux F Y.outer = outerFlux S.1 deg (φ '' closedBox) F + flux F (outerSpokes deg K))
    (hset : outerSet φ T.1 = outerSet φ S.1) :
    SameFlux (outerSet φ T.1) X.outer Y.outer := fun F hF => by
  have hcl : IsClosed (outerSet φ T.1) :=
    (isCompact_flowSet T.1).isClosed.inter (hφ.1.isOpenMap _ isOpen_modelBox).isClosed_compl
  have : TietzeExtension.{0, 0} (ChainLinking.V →L[ℝ] ℝ) := TietzeExtension.of_tvs ℝ
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hcl
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hF⟩
  have heq : EqOn G F (outerSet φ T.1) := fun x hx => congr($hG ⟨x, hx⟩)
  obtain ⟨s, t, d, hd⟩ := X.isDrawing
  obtain ⟨s', t', d', hd'⟩ := Y.isDrawing
  rw [← flux_congr (heq.mono X.outer_subset), ← flux_congr (heq.mono (hset ▸ Y.outer_subset)),
    hX G G.continuous, hY G G.continuous]
  congr 1
  refine outerFlux_eq deg ((isCompact_box 1).image hφ.1.continuous).isClosed (fun x hx => ?_)
    G.continuous.continuousOn
  have hno : ∀ {Q : SpacePicture V' (CouponColour V')}, Q.points ⊆ closedBox →
      x ∉ (Q.map (I := 𝓡 3) φ).ribbons := fun hQ ⟨y, hy, e⟩ =>
    hx ⟨y.framed.proj, hQ (.inl ⟨y, hy, rfl⟩), congrArg (fun z => z.framed.proj) e⟩
  rw [X.agrees.2.1, Y.agrees.2.1]
  exact ⟨fun h => .inl (h.resolve_right (hno (points_subset_closedBox hd))),
    fun h => .inl (h.resolve_right (hno (points_subset_closedBox hd')))⟩

/-- Up to one shift, the self-linking of graphs that agree outside a cube is the exponent of the
diagrams inside it. -/
theorem exists_shift_selfLinking_agrees (deg : V' → ℤ) {n : ℕ} {s t : List (TangleEnd V')}
    {d : Fin n → SlicedTangle V' (CouponColour V') s t}
    {P : Fin n → SpacePicture V' (CouponColour V')}
    {T : Fin n → ClosedEmbeddedRibbonGraph V' (CouponColour V') (𝓡 3) ChainLinking.V}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (h : ∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) :
    ∃ K₀ : ℝ, ∀ i, IsBalanced (T i).1 deg →
      selfLinking deg (T i).1 = K₀ + (((d i).slices.map (sliceExponent deg)).sum : ℤ) := by
  by_cases hex : ∃ i, IsBalanced (T i).1 deg
  swap
  · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hex⟩
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨Ψ, -, hΨ, δ, hδ, hbox⟩ := exists_pushOff hφ h
  choose X hout hcross using fun i => exists_split (deg := deg) (c := 1)
    (fun _ _ _ _ _ hε hc => crossPairing_eq_sign hε hc) hφ (h i).1 (h i).2
  refine ⟨selfLinking deg (T i₀).1 - (((d i₀).slices.map (sliceExponent deg)).sum : ℤ),
    fun i hi => ?_⟩
  have hset : outerSet φ (T i).1 = outerSet φ (T i₀).1 :=
    outerSet_eq hφ (h i).1 (h i₀).1 (h i).2 (h i₀).2
  obtain ⟨ε, ⟨e1, e2⟩, e3, e4, e5⟩ :=
    (((X i).eventually_selfLinking_eq hφ (hΨ i) hδ hbox hi).and
      ((X i₀).eventually_selfLinking_eq hφ (hΨ i₀) hδ hbox hi₀)).and
    ((hcross i).and ((hcross i₀).and ((X i).eventually_outerPairing_eq hφ (hΨ i) hδ hbox (X i₀)
      hi hi₀ (sameFlux_outer hφ (hout i) (hout i₀) hset) hset))) |>.exists
  rw [e1, e2, e3, e4, e5]
  ring

/-- Up to one shift, the self-linking of graphs that agree outside a cube is a fixed multiple of
the exponent of the diagrams inside it. -/
theorem exists_selfLinking_agrees (deg : V' → ℤ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (φ : ChainLinking.V → ChainLinking.V)
      (K : RibbonPicture V' (CouponColour V') (𝓡 3) ChainLinking.V)
      (n : ℕ) (s t : List (TangleEnd V'))
      (d : Fin n → SlicedTangle V' (CouponColour V') s t)
      (P : Fin n → SpacePicture V' (CouponColour V'))
      (T : Fin n → ClosedEmbeddedRibbonGraph V' (CouponColour V') (𝓡 3) ChainLinking.V),
      IsPositiveEmbedding (standardOrientation 3) φ →
      (∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) →
      ∃ K₀ : ℝ, ∀ i, IsBalanced (T i).1 deg →
        selfLinking deg (T i).1 =
          K₀ + c * (((d i).slices.map (sliceExponent deg)).sum : ℤ) :=
  ⟨1, one_ne_zero, fun _ _ _ _ _ _ _ _ hφ h => by
    simpa using exists_shift_selfLinking_agrees deg hφ h⟩

end Canon.Skein.RibbonLinking
