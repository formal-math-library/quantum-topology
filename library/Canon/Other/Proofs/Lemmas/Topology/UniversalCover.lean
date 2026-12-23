import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Simply connected coverings

A path connected, locally path connected space in which every point has a neighbourhood whose
loops are null-homotopic in the whole space has a simply connected covering: the fibre over a
point consists of the homotopy classes of paths that lead to it from a base point.

## Main results

* `Canon.exists_simplyConnected_covering`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

universe u

/-- A local homeomorphism onto a locally path connected space has a locally path connected
source. -/
theorem locallyPathConnectedSpace_of_isLocalHomeomorph {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [LocallyPathConnectedSpace X] {p : E → X} (hp : IsLocalHomeomorph p) :
    LocallyPathConnectedSpace E := by
  constructor
  intro e
  refine Filter.hasBasis_self.2 fun U hU => ?_
  obtain ⟨O, hOU, hO, heO⟩ := mem_nhds_iff.1 hU
  obtain ⟨φ, heφ, rfl⟩ := hp e
  have hopen : IsOpen (φ '' (φ.source ∩ O)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter hO) inter_subset_left
  obtain ⟨V, ⟨hV, heV, hVc⟩, hVs⟩ :=
    (isOpen_isPathConnected_basis (φ e)).mem_iff.1 (hopen.mem_nhds ⟨e, ⟨heφ, heO⟩, rfl⟩)
  have hVt : V ⊆ φ.target :=
    hVs.trans (by rintro _ ⟨x, hx, rfl⟩; exact φ.map_source hx.1)
  refine ⟨φ.symm '' V, (φ.isOpen_image_symm_of_subset_target hV hVt).mem_nhds
    ⟨φ e, heV, φ.left_inv heφ⟩, hVc.image' (φ.continuousOn_symm.mono hVt), ?_⟩
  rintro _ ⟨_, hy, rfl⟩
  obtain ⟨x, ⟨hx, hxO⟩, rfl⟩ := hVs hy
  rw [φ.left_inv hx]
  exact hOU hxO

variable {X : Type u} [TopologicalSpace X]

/-- A set is good when it is open, path connected, and two paths in it with the same ends are
homotopic in the whole space. -/
private def Good (U : Set X) : Prop :=
  IsOpen U ∧ IsPathConnected U ∧
    ∀ (a b : X) (p q : Path a b), range p ⊆ U → range q ⊆ U → mk p = mk q

private lemma mk_eq_of_loops {N : Set X}
    (h : ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a)) {a b : X}
    {p q : Path a b} (hp : range p ⊆ N) (hq : range q ⊆ N) : mk p = mk q := by
  have hl : mk (p.trans q.symm) = Quotient.refl a :=
    Path.Homotopic.Quotient.eq.2 (h a _ (by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset hp hq))
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hl
  calc mk p = ((mk p).trans (mk q).symm).trans (mk q) := by
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
    _ = mk q := by rw [hl, Path.Homotopic.Quotient.refl_trans]

variable [PathConnectedSpace X]

/-- The class of a chosen path from `x₀` to a point of the good set `U`, through a chosen point
of `U`. -/
private def lab (x₀ : X) (U : {U : Set X // Good U}) (x : X) : Quotient x₀ x :=
  open scoped Classical in
  if h : x ∈ U.1 then
    (mk (PathConnectedSpace.somePath x₀ U.2.2.1.nonempty.choose)).trans
      (mk (U.2.2.1.joinedIn _ U.2.2.1.nonempty.choose_spec x h).somePath)
  else mk (PathConnectedSpace.somePath x₀ x)

private lemma lab_trans (x₀ : X) (U : {U : Set X // Good U}) {a b : X} (q : Path a b)
    (hq : range q ⊆ U.1) : lab x₀ U b = (lab x₀ U a).trans (mk q) := by
  have ha : a ∈ U.1 := hq ⟨0, q.source⟩
  have hb : b ∈ U.1 := hq ⟨1, q.target⟩
  simp only [lab, dif_pos ha, dif_pos hb, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.mk_trans (JoinedIn.somePath _) q,
    U.2.2.2 _ _ (JoinedIn.somePath (U.2.2.1.joinedIn _ U.2.2.1.nonempty.choose_spec b hb))
      ((JoinedIn.somePath (U.2.2.1.joinedIn _ U.2.2.1.nonempty.choose_spec a ha)).trans q)]
  · rintro _ ⟨t, rfl⟩
    exact JoinedIn.somePath_mem _ t
  · rw [Path.trans_range]
    refine union_subset ?_ hq
    rintro _ ⟨t, rfl⟩
    exact JoinedIn.somePath_mem _ t

/-- The change of coordinate between two good sets. -/
private def change (x₀ : X) (U V : {U : Set X // Good U}) (x : X) : Quotient x₀ x₀ :=
  (lab x₀ U x).trans (lab x₀ V x).symm

private lemma change_eq (x₀ : X) (U V : {U : Set X // Good U}) {a b : X} (q : Path a b)
    (hU : range q ⊆ U.1) (hV : range q ⊆ V.1) : change x₀ U V b = change x₀ U V a := by
  rw [change, change, lab_trans x₀ U q hU, lab_trans x₀ V q hV]
  generalize lab x₀ U a = A
  generalize lab x₀ V a = B
  induction A using Path.Homotopic.Quotient.ind with | mk A => ?_
  induction B using Path.Homotopic.Quotient.ind with | mk B => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (mk q), Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.mk_symm]

variable [LocallyPathConnectedSpace X]

/-- A path connected, locally path connected space with small loops null-homotopic has a simply
connected covering. -/
theorem exists_simplyConnected_covering
    (h : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X), IsCoveringMap p ∧
      Function.Surjective p ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let ι := {U : Set X // Good U}
  have hex : ∀ x : X, ∃ U : ι, x ∈ U.1 := fun x => by
    obtain ⟨N, hN, hl⟩ := h x
    obtain ⟨U, ⟨hU, hxU, hUc⟩, hUN⟩ := (isOpen_isPathConnected_basis x).mem_iff.1 hN
    exact ⟨⟨U, hU, hUc, fun a b p q hp hq => mk_eq_of_loops hl (hp.trans hUN) (hq.trans hUN)⟩,
      hxU⟩
  let _ : TopologicalSpace (Quotient x₀ x₀) := ⊥
  have : DiscreteTopology (Quotient x₀ x₀) := ⟨rfl⟩
  let idx : X → ι := fun x => (hex x).choose
  have hidx : ∀ x, x ∈ (idx x).1 := fun x => (hex x).choose_spec
  let Z : FiberBundleCore ι X (Quotient x₀ x₀) :=
    { baseSet := fun U => U.1
      isOpen_baseSet := fun U => U.2.1
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun U V x g => g.trans (change x₀ U V x)
      coordChange_self := fun U x _ g => by simp [change]
      continuousOn_coordChange := fun U V => by
        rintro ⟨x, g⟩ ⟨hx, -⟩
        refine (continuousAt_const (y := g.trans (change x₀ U V x))).congr ?_
          |>.continuousWithinAt
        obtain ⟨W, ⟨hW, hxW, hWc⟩, hWs⟩ := (isOpen_isPathConnected_basis x).mem_iff.1
          ((U.2.1.inter V.2.1).mem_nhds hx)
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
          continuous_snd.continuousAt.eventually
            (show ∀ᶠ g' in 𝓝 g, g' = g by simp [nhds_discrete])] with z hz hz'
        have hj := hWc.joinedIn x hxW z.1 hz
        have hjs : range hj.somePath ⊆ U.1 ∩ V.1 := by
          rintro _ ⟨t, rfl⟩
          exact hWs (hj.somePath_mem t)
        rw [hz', change_eq x₀ U V hj.somePath (hjs.trans inter_subset_left)
          (hjs.trans inter_subset_right)]
      coordChange_comp := fun U V W x _ g => by
        simp only [change, Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (lab x₀ V x).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] }
  let p : Z.TotalSpace → X := Bundle.TotalSpace.proj
  have cov : IsCoveringMap p := FiberBundle.isCoveringMap
  -- the class of paths from the base point that a point of the covering stands for
  let cls : (e : Z.TotalSpace) → Quotient x₀ e.1 := fun e =>
    (show Quotient x₀ x₀ from e.2).trans (lab x₀ (idx e.1) e.1)
  have hcls : ∀ (U : ι) (e : Z.TotalSpace), e.1 ∈ U.1 →
      cls e = ((Z.localTriv U e).2).trans (lab x₀ U e.1) := fun U e _ => by
    show _ = ((show Quotient x₀ x₀ from e.2).trans (change x₀ (idx e.1) U e.1)).trans _
    generalize hg : (show Quotient x₀ x₀ from e.2) = g
    show (show Quotient x₀ x₀ from e.2).trans _ = _
    rw [hg]
    simp [change, Path.Homotopic.Quotient.trans_assoc]
  -- along a path the class changes by the path
  have hpath : ∀ {a b : Z.TotalSpace} (Γ : Path a b),
      cls b = (cls a).trans (mk (Γ.map cov.continuous)) := by
    intro a b Γ
    set γ := Γ.map cov.continuous
    obtain ⟨c, hc⟩ : ∃ c : (t : I) → Quotient x₀ (γ t), ∀ t, c t = cls (Γ t) :=
      ⟨fun t => cls (Γ t), fun _ => rfl⟩
    let ψ : I → Quotient x₀ (γ 1) := fun t => (c t).trans (mk (γ.subpath t 1))
    have hψ : IsLocallyConstant ψ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨U, hU⟩ := hex (p (Γ t))
      have hsrc : ∀ e : Z.TotalSpace, e.1 ∈ U.1 → e ∈ (Z.localTriv U).source := fun e he => he
      have hcont : ContinuousAt (fun s => (Z.localTriv U (Γ s)).2) t :=
        (continuous_snd.continuousAt.comp ((Z.localTriv U).continuousAt (hsrc _ hU))).comp
          Γ.continuous.continuousAt
      have hball : ∀ᶠ s in 𝓝 t, uIcc t s ⊆ γ ⁻¹' U.1 := by
        obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
          ((γ.continuous.continuousAt (x := t)).preimage_mem_nhds (U.2.1.mem_nhds hU))
        filter_upwards [Metric.ball_mem_nhds t hε] with s hs v hv
        refine hb (Metric.mem_ball.2 ?_)
        have hv' : (v : ℝ) ∈ uIcc (t : ℝ) (s : ℝ) :=
          (mem_uIcc.1 hv).elim (fun h => mem_uIcc.2 (.inl h)) (fun h => mem_uIcc.2 (.inr h))
        rw [Subtype.dist_eq, Real.dist_eq]
        refine (abs_sub_left_of_mem_uIcc hv').trans_lt ?_
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hs
      filter_upwards [hball, hcont.eventually
        (show ∀ᶠ g in 𝓝 (Z.localTriv U (Γ t)).2, g = (Z.localTriv U (Γ t)).2 by
          simp [nhds_discrete])] with s hs hg
      have hr : range (γ.subpath t s) ⊆ U.1 := by
        rw [Path.range_subpath]
        exact image_subset_iff.2 hs
      have hsU : (Γ s).1 ∈ U.1 := hs right_mem_uIcc
      have key : mk (γ.subpath t 1) = (mk (γ.subpath t s)).trans (mk (γ.subpath s 1)) := by
        rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨(Path.Homotopy.subpathTransSubpath γ t s 1).symm⟩
      obtain ⟨g, hg1, hg2⟩ : ∃ g : Quotient x₀ x₀, c t = g.trans (lab x₀ U (γ t)) ∧
          c s = g.trans (lab x₀ U (γ s)) :=
        ⟨(Z.localTriv U (Γ t)).2, (hc t).trans (hcls U (Γ t) hU),
          ((hc s).trans (hcls U (Γ s) hsU)).trans (by rw [hg]; rfl)⟩
      show ψ s = ψ t
      simp only [ψ]
      rw [hg1, hg2, lab_trans x₀ U (γ.subpath t s) hr, key]
      simp [Path.Homotopic.Quotient.trans_assoc]
    have h01 := hψ.apply_eq_of_preconnectedSpace 1 0
    have e0 : ∀ (e : Z.TotalSpace), e = a → ∀ (he : p a = e.1),
        cls e = (cls a).cast rfl he.symm := by
      rintro e rfl _
      exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
    have e1 : ∀ (e : Z.TotalSpace), e = b → ∀ (he : p b = e.1),
        cls e = (cls b).cast rfl he.symm := by
      rintro e rfl _
      exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
    have hb1 : c 1 = (cls b).cast rfl γ.target :=
      (hc 1).trans (e1 (Γ 1) Γ.target (congrArg p Γ.target.symm))
    have hb0 : c 0 = (cls a).cast rfl γ.source :=
      (hc 0).trans (e0 (Γ 0) Γ.source (congrArg p Γ.source.symm))
    simp only [ψ, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.subpath_zero_one, hb0, hb1] at h01
    have huncast : ∀ {x y : X} (A : Quotient x₀ x) (B : Quotient x₀ y) (q : Path x y)
        {x' y' : X} (hx : x' = x) (hy : y' = y),
        B.cast rfl hy = (A.cast rfl hx).trans (mk (q.cast hx hy)) → B = A.trans (mk q) := by
      intro x y A B q x' y' hx hy hh
      subst hx hy
      simpa using hh
    exact huncast _ _ _ _ _ h01
  have hsurj : Function.Surjective p := fun x => ⟨⟨x, Quotient.refl x₀⟩, rfl⟩
  have hinj : ∀ e e' : Z.TotalSpace, e.1 = e'.1 → HEq (cls e) (cls e') → e = e' := by
    rintro ⟨x, g⟩ ⟨x', g'⟩ (rfl : x = x') hc
    have key : ∀ {g g' : Quotient x₀ x₀} {q : Quotient x₀ x}, g.trans q = g'.trans q → g = g' :=
      fun {g g' q} hq => by
        have := congrArg (fun c => c.trans q.symm) hq
        simpa [Path.Homotopic.Quotient.trans_assoc] using this
    exact congrArg (Bundle.TotalSpace.mk x) (key (eq_of_heq hc))
  refine ⟨Z.TotalSpace, inferInstance, p, cov, hsurj,
    simply_connected_iff_paths_homotopic'.2 ⟨⟨⟨⟨x₀, Quotient.refl x₀⟩⟩, fun e e' => ?_⟩,
      fun {e e'} P Q => ?_⟩,
    locallyPathConnectedSpace_of_isLocalHomeomorph cov.isLocalHomeomorph⟩
  · obtain ⟨γ, hγ⟩ : ∃ γ : Path e.1 e'.1, (cls e).trans (mk γ) = cls e' := by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective ((cls e).symm.trans (cls e'))
      refine ⟨γ, ?_⟩
      rw [hγ, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    let Γ := cov.liftPath γ.toContinuousMap e γ.source
    have hΓ : ∀ t, p (Γ t) = γ t := congrFun (cov.liftPath_lifts γ.toContinuousMap e γ.source)
    let P : Path e (Γ 1) := ⟨Γ, cov.liftPath_zero .., rfl⟩
    have h1 : p (Γ 1) = p e' := (hΓ 1).trans γ.target
    have hP := hpath P
    have hmap : P.map cov.continuous = γ.cast rfl h1 := Path.ext (funext hΓ)
    rw [hmap] at hP
    have he : Γ 1 = e' := by
      refine hinj _ _ h1 ?_
      rw [hP, ← hγ]
      clear_value P
      revert hP
      intro _
      have : ∀ {y : X} (hy : y = e'.1), HEq ((cls e).trans (mk (γ.cast rfl hy)))
          ((cls e).trans (mk γ)) := by
        rintro _ rfl
        rfl
      exact this h1
    exact ⟨P.cast rfl he.symm⟩
  · refine Path.Homotopic.Quotient.eq.1 (cov.injective_path_homotopic_map e e' ?_)
    have hP := hpath P
    rw [hpath Q] at hP
    have := congrArg (fun c => (cls e).symm.trans c) hP
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at this
    exact this.symm

end Canon

end
