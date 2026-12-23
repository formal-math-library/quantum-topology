import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

/-!
# Extending a homomorphism of the fundamental group of an open subspace

A homomorphism from the group of an open subspace `U` that kills the small loops near every
point of the space extends to the whole space: the covering of `U` that it classifies extends,
and its monodromy restricts to the homomorphism on the loops in `U`.

## Main results

* `Canon.exists_perm_extending`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X G : Type*} [TopologicalSpace X] [Group G] {U : Set X} [PathConnectedSpace U] {x₀ : U}
  (ψ : FundamentalGroup U x₀ →* G)

/-- A chosen path from the base point, constant at the base point. -/
private def pathTo (a : U) : Path x₀ a :=
  open scoped Classical in
  if h : a = x₀ then (Path.refl x₀).cast rfl h else PathConnectedSpace.somePath x₀ a

private lemma pathTo_self : pathTo (x₀ := x₀) x₀ = Path.refl x₀ := by
  rw [pathTo, dif_pos rfl]; rfl

/-- The value of a homomorphism on a path, closed up by the chosen paths. -/
private def pathValue {a b : U} (q : Quotient a b) : G :=
  (ψ (FundamentalGroup.fromPath (((mk (pathTo a)).trans q).trans (mk (pathTo b)).symm)))⁻¹

private lemma pathValue_trans {a b c : U} (q : Quotient a b) (q' : Quotient b c) :
    pathValue ψ (q.trans q') = pathValue ψ q * pathValue ψ q' := by
  have key : ((mk (pathTo (x₀ := x₀) a)).trans (q.trans q')).trans (mk (pathTo c)).symm =
      (((mk (pathTo (x₀ := x₀) a)).trans q).trans (mk (pathTo (x₀ := x₀) b)).symm).trans
        (((mk (pathTo (x₀ := x₀) b)).trans q').trans (mk (pathTo (x₀ := x₀) c)).symm) := by
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk (pathTo b)).symm,
      Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [pathValue, pathValue, pathValue, key, ← mul_inv_rev, ← map_mul]
  rfl

private lemma pathValue_refl (a : U) : pathValue ψ (Quotient.refl a) = 1 :=
  mul_eq_left.1 (show pathValue ψ (Quotient.refl a) * pathValue ψ (Quotient.refl a) = _ by
    rw [← pathValue_trans, Path.Homotopic.Quotient.trans_refl])

private lemma pathValue_symm {a b : U} (q : Quotient a b) :
    pathValue ψ q.symm = (pathValue ψ q)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← pathValue_trans]; simp [pathValue_refl])

private lemma pathValue_cast {a b a' b' : U} (q : Quotient a b) (ha : a' = a) (hb : b' = b) :
    pathValue ψ (q.cast ha hb) = pathValue ψ q := by
  subst ha hb; rw [Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma pathValue_loop (γ : Path x₀ x₀) :
    pathValue ψ (mk γ) = (ψ (FundamentalGroup.fromPath (mk γ)))⁻¹ := by
  have hs : (Quotient.refl x₀).symm = Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  rw [pathValue, pathTo_self, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, hs, Path.Homotopic.Quotient.trans_refl]

/-- Loops in `U` that stay in `V` are killed. -/
private def Kills (V : Set X) : Prop :=
  ∀ (a : U) (c : Path x₀ a) (l : Path a a), (∀ t, (l t : X) ∈ V) →
    ψ (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1

private lemma Kills.pathValue_eq {V : Set X} (hV : Kills ψ V) {a b : U} {q q' : Path a b}
    (hq : ∀ t, (q t : X) ∈ V) (hq' : ∀ t, (q' t : X) ∈ V) :
    pathValue ψ (mk q) = pathValue ψ (mk q') := by
  have h := hV a (pathTo a) (q.trans q'.symm) fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact hq _
    · exact hq' _
  refine mul_inv_eq_one.1 ?_
  rw [← pathValue_symm, ← pathValue_trans, pathValue]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h
  rw [h, inv_one]

/-- A homomorphism of the group of an open subspace that kills small loops extends. -/
theorem exists_perm_extending [LocallyPathConnectedSpace X] (hU : IsOpen U)
    (hbasis : ∀ p ∉ U, ∀ V ∈ 𝓝 p, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((↑) ⁻¹' W : Set U))
    (hkill : ∀ p : X, ∃ V ∈ 𝓝 p, ∀ (a : U) (c : Path x₀ a) (l : Path a a),
      (∀ t, (l t : X) ∈ V) → ψ (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1) :
    ∃ Ψ : FundamentalGroup X x₀ →* Equiv.Perm G, ∀ γ,
      Ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀ γ) =
        Equiv.mulRight (ψ γ)⁻¹ := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hsmall : ∀ p : X, ∀ V ∈ 𝓝 p, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((↑) ⁻¹' W : Set U) := by
    intro p V hV
    by_cases hp : p ∈ U
    · obtain ⟨W, ⟨hW, hpW, hWc⟩, hWV⟩ := (isOpen_isPathConnected_basis p).mem_iff.1
        (inter_mem hV (hU.mem_nhds hp))
      exact ⟨W, hW, hpW, fun x hx => (hWV hx).1, hWc.preimage_coe fun x hx => (hWV hx).2⟩
    · exact hbasis p hp V hV
  -- the charts
  let ι := {W : Set X // IsOpen W ∧ IsPathConnected ((↑) ⁻¹' W : Set U) ∧ Kills ψ W}
  have hchart : ∀ p : X, ∃ i : ι, p ∈ i.1 := by
    intro p
    obtain ⟨V, hV, hk⟩ := hkill p
    obtain ⟨W, hW, hpW, hWV, hWc⟩ := hsmall p V hV
    exact ⟨⟨W, hW, hWc, fun a c l hl => hk a c l fun t => hWV (hl t)⟩, hpW⟩
  let base : ι → U := fun i => i.2.2.1.nonempty.choose
  have hbase : ∀ i : ι, (base i : X) ∈ i.1 := fun i => i.2.2.1.nonempty.choose_spec
  let lab : ι → U → G := fun i r => if h : (r : X) ∈ i.1 then
    pathValue ψ (mk (i.2.2.1.joinedIn (base i) (hbase i) r h).somePath) else 1
  have hlab : ∀ (i : ι) {a b : U} (q : Path a b), (∀ t, (q t : X) ∈ i.1) →
      lab i b = lab i a * pathValue ψ (mk q) := by
    intro i a b q hq
    have ha : (a : X) ∈ i.1 := by simpa using hq 0
    have hb : (b : X) ∈ i.1 := by simpa using hq 1
    simp only [lab, dif_pos ha, dif_pos hb, ← pathValue_trans, ← Path.Homotopic.Quotient.mk_trans]
    refine i.2.2.2.pathValue_eq ψ
      (fun t => (i.2.2.1.joinedIn (base i) (hbase i) b hb).somePath_mem t) fun t => ?_
    rw [Path.trans_apply]
    split_ifs
    · exact (i.2.2.1.joinedIn (base i) (hbase i) a ha).somePath_mem _
    · exact hq _
  -- the changes of chart
  have hloc : ∀ (i j : ι) (p : X), p ∈ i.1 ∩ j.1 → ∃ W : Set X, W ∈ 𝓝 p ∧ ∃ g, ∀ r : U,
      (r : X) ∈ W → lab i r * (lab j r)⁻¹ = g := by
    intro i j p hp
    obtain ⟨W, hW, hpW, hWV, hWc⟩ := hsmall p _ ((i.2.1.inter j.2.1).mem_nhds hp)
    obtain ⟨r₀, hr₀⟩ := hWc.nonempty
    refine ⟨W, hW.mem_nhds hpW, lab i r₀ * (lab j r₀)⁻¹, fun r hr => ?_⟩
    have hJ := hWc.joinedIn r₀ hr₀ r hr
    rw [hlab i hJ.somePath fun t => (hWV (hJ.somePath_mem t)).1,
      hlab j hJ.somePath fun t => (hWV (hJ.somePath_mem t)).2, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left]
  let c : ι → ι → X → G := fun i j p =>
    if h : p ∈ i.1 ∩ j.1 then (hloc i j p h).choose_spec.2.choose else 1
  have hc : ∀ i j p, p ∈ i.1 ∩ j.1 →
      ∀ᶠ q in 𝓝 p, ∀ r : U, (r : X) = q → lab i r * (lab j r)⁻¹ = c i j p := fun i j p hp => by
    filter_upwards [(hloc i j p hp).choose_spec.1] with q hq r hr
    simp only [c, dif_pos hp]
    exact (hloc i j p hp).choose_spec.2.choose_spec r (hr ▸ hq)
  have hmeet : ∀ (p : X), ∀ V ∈ 𝓝 p, ∃ r : U, (r : X) ∈ V := fun p V hV => by
    obtain ⟨W, -, -, hWV, hWc⟩ := hsmall p V hV
    obtain ⟨r, hr⟩ := hWc.nonempty
    exact ⟨r, hWV hr⟩
  have hc_self : ∀ i j (r : U), (r : X) ∈ i.1 ∩ j.1 → c i j r = lab i r * (lab j r)⁻¹ :=
    fun i j r hr => ((hc i j r hr).self_of_nhds r rfl).symm
  have hceq : ∀ i j p, p ∈ i.1 ∩ j.1 → ∀ᶠ q in 𝓝 p, c i j q = c i j p := fun i j p hp => by
    filter_upwards [(i.2.1.inter j.2.1).mem_nhds hp, eventually_eventually_nhds.2 (hc i j p hp)]
      with q hq h
    obtain ⟨r, h₁, h₂⟩ := hmeet q _ (inter_mem h (hc i j q hq))
    exact (h₂ r rfl).symm.trans (h₁ r rfl)
  let idx : X → ι := fun x => (hchart x).choose
  let Z : FiberBundleCore ι X G :=
    { baseSet := fun i => i.1
      isOpen_baseSet := fun i => i.2.1
      indexAt := idx
      mem_baseSet_at := fun x => (hchart x).choose_spec
      coordChange := fun i j p g => g * c i j p
      coordChange_self := fun i p hp g => by
        obtain ⟨r, hr⟩ := hmeet p _ (hc i i p ⟨hp, hp⟩)
        rw [← hr r rfl, mul_inv_cancel, mul_one]
      continuousOn_coordChange := fun i j => by
        rintro ⟨p, g⟩ ⟨hp, -⟩
        refine (continuousAt_const (y := g * c i j p)).congr ?_ |>.continuousWithinAt
        filter_upwards [continuous_fst.continuousAt.eventually (hceq i j p hp),
          continuous_snd.continuousAt.eventually
            (show ∀ᶠ g' in 𝓝 g, g' = g by simp [nhds_discrete])] with q h₁ h₂
        rw [h₁, h₂]
      coordChange_comp := fun i j k p hp g => by
        obtain ⟨r, ⟨h₁, h₂⟩, h₃⟩ := hmeet p _ (inter_mem (inter_mem (hc i j p hp.1)
          (hc j k p ⟨hp.1.2, hp.2⟩)) (hc i k p ⟨hp.1.1, hp.2⟩))
        rw [mul_assoc, ← h₁ r rfl, ← h₂ r rfl, ← h₃ r rfl, mul_assoc, inv_mul_cancel_left] }
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) := FiberBundle.isCoveringMap
  -- a global coordinate over `U`
  let pt : U → G → Z.TotalSpace := fun r g => ⟨(r : X), g * (lab (idx r) r)⁻¹⟩
  let φ : G ≃ (Bundle.TotalSpace.proj : Z.TotalSpace → X) ⁻¹' {(x₀ : X)} :=
    { toFun := fun g => ⟨pt x₀ g, rfl⟩
      invFun := fun e => (show G from e.1.2) * lab (idx x₀) x₀
      left_inv := fun g => by simp [pt]
      right_inv := by
        rintro ⟨⟨x, g⟩, hx⟩
        obtain rfl : x = x₀ := hx
        exact Subtype.ext (congrArg (Bundle.TotalSpace.mk (x₀ : X))
          (mul_inv_cancel_right (show G from g) _)) }
  have hlift : ∀ (γ : Path x₀ x₀) (g : G),
      cov.monodromy (mk (γ.map continuous_subtype_val)) (φ g) =
        φ (g * pathValue ψ (mk γ)) := by
    intro γ g
    let coord : I → G := fun t => g * pathValue ψ (mk (γ.subpath 0 t))
    have hcoord : ∀ (i : ι) (t t' : I), (∀ u ∈ uIcc t t', (γ u : X) ∈ i.1) →
        coord t' * (lab i (γ t'))⁻¹ = coord t * (lab i (γ t))⁻¹ := by
      intro i t t' h
      have e : mk (γ.subpath 0 t') = (mk (γ.subpath 0 t)).trans (mk (γ.subpath t t')) := by
        rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨(Path.Homotopy.subpathTransSubpath γ 0 t t').symm⟩
      have hr : ∀ u, (γ.subpath t t' u : X) ∈ i.1 := fun u => by
        have := mem_range_self (f := γ.subpath t t') u
        rw [Path.range_subpath] at this
        obtain ⟨v, hv, hv'⟩ := this
        rw [← hv']
        exact h v hv
      simp only [coord]
      rw [e, pathValue_trans, hlab i (γ.subpath t t') hr, mul_inv_rev]
      simp only [mul_assoc]
      rw [mul_inv_cancel_left]
    let Γ : I → Z.TotalSpace := fun t => pt (γ t) (coord t)
    have hΓ : Continuous Γ := continuous_iff_continuousAt.2 fun t => by
      obtain ⟨i, hi⟩ := hchart (γ t : X)
      have ho : IsOpen ((fun u => (γ u : X)) ⁻¹' i.1) :=
        i.2.1.preimage (continuous_subtype_val.comp γ.continuous)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho t hi
      refine ContinuousAt.congr (f := fun u => (Z.localTriv i).toOpenPartialHomeomorph.symm
        ((γ u : X), coord t * (lab i (γ t))⁻¹)) ?_ ?_
      · exact ContinuousAt.comp (g := (Z.localTriv i).toOpenPartialHomeomorph.symm)
          ((Z.localTriv i).toOpenPartialHomeomorph.continuousAt_symm
            ((Z.localTriv i).mem_target.2 hi))
          ((continuous_subtype_val.comp γ.continuous).prodMk continuous_const).continuousAt
      · filter_upwards [Metric.ball_mem_nhds t hε] with u hu
        have hu' : (γ u : X) ∈ i.1 ∩ (idx (γ u : X)).1 :=
          ⟨hball hu, (hchart (γ u : X)).choose_spec⟩
        have := hcoord i t u fun v hv => hball <| Metric.mem_ball.2 <|
          (abs_sub_left_of_mem_uIcc (a := (t : ℝ)) (b := u)
            (mem_uIcc.2 ((mem_uIcc.1 hv).imp id id))).trans_lt <| by
              simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hu
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        show (coord t * (lab i (γ t))⁻¹) * c i (idx (γ u : X)) (γ u) = _
        rw [hc_self _ _ _ hu', ← this, ← mul_assoc, inv_mul_cancel_right]
    let P : Path (pt x₀ g) (pt x₀ (g * pathValue ψ (mk γ))) :=
      { toFun := Γ
        continuous_toFun := hΓ
        source' := by
          show pt (γ 0) (g * pathValue ψ (mk (γ.subpath 0 0))) = _
          rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl, pathValue_refl, mul_one, γ.source]
        target' := by
          show pt (γ 1) (g * pathValue ψ (mk (γ.subpath 0 1))) = _
          rw [Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, pathValue_cast, γ.target] }
    refine cov.monodromy_eq_of_map_eq (mk P) ?_
    rw [← Path.Homotopic.Quotient.mk_map]
    exact congrArg mk (Path.ext (funext fun u => rfl))
  let m : FundamentalGroup X x₀ →* Equiv.Perm G :=
    φ.symm.permCongrHom.toMonoidHom.comp (cov.monodromyPerm (x₀ : X))
  refine ⟨m, fun γ => Equiv.ext fun g => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  show φ.symm (cov.monodromy (mk (γ.map continuous_subtype_val)) (φ g)) = g * (ψ _)⁻¹
  rw [hlift, φ.symm_apply_apply, pathValue_loop]

end Canon

end
