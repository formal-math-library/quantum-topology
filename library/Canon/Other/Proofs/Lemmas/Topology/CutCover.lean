import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# The fundamental group of a space with a cut

Let `R` be a dense open subset of a space, `x₀` a point of it and `N` an open cover. An edge loop
goes out from `x₀` in `R`, crosses one member of the cover and comes back in `R`. The edge loops
generate the fundamental group when `R` is path connected, and labels of the pieces of `R` in
each member of the cover, agreeing up to a locally constant factor on overlaps, give a
homomorphism of the fundamental group that reads off the quotient of the labels at the two ends
of the crossing.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {ι G : Type*} [Group G]

/-- A loop at `x₀` that goes to `a` in `R`, from `a` to `b` in `N` and back in `R`. -/
def IsEdgeLoop (R N : Set X) {x₀ : X} (a b : X) (γ : FundamentalGroup X x₀) : Prop :=
  ∃ (pa : Path x₀ a) (p : Path a b) (pb : Path b x₀), range pa ⊆ R ∧ range p ⊆ N ∧ range pb ⊆ R ∧
    γ = FundamentalGroup.fromPath (mk ((pa.trans p).trans pb))

lemma IsEdgeLoop.left_mem {R N : Set X} {x₀ a b : X} {γ : FundamentalGroup X x₀}
    (h : IsEdgeLoop R N a b γ) : a ∈ N ∩ R :=
  let ⟨pa, p, _, hpa, hp, _, _⟩ := h
  ⟨hp ⟨0, p.source⟩, hpa ⟨1, pa.target⟩⟩

lemma IsEdgeLoop.right_mem {R N : Set X} {x₀ a b : X} {γ : FundamentalGroup X x₀}
    (h : IsEdgeLoop R N a b γ) : b ∈ N ∩ R :=
  let ⟨_, p, pb, _, hp, hpb, _⟩ := h
  ⟨hp ⟨1, p.target⟩, hpb ⟨0, pb.source⟩⟩

private lemma mem_of_range {a b : X} {p : Path a b} {S : Set X} (h : range p ⊆ S) (t : I) :
    p t ∈ S :=
  h ⟨t, rfl⟩

private lemma mk_eq_subpath_trans {a b : X} (γ : Path a b) {u : I} (hu : u = 1)
    (q : Path (γ u) b) :
    mk γ = ((mk (((γ.subpath 0 u).cast γ.source.symm rfl).trans q)).trans
      (Quotient.symm (mk (q.cast ((congrArg γ hu).trans γ.target).symm rfl)))) := by
  subst hu
  have key : ∀ (y : X) (h : y = b) (δ : Path a y) (q' : Path y b),
      mk (δ.cast rfl h.symm) =
        ((mk (δ.trans q')).trans (Quotient.symm (mk (q'.cast h.symm rfl)))) := by
    rintro y rfl δ q'
    simp [Path.Homotopic.Quotient.trans_assoc]
  rw [← key _ γ.target _ q, Path.subpath_zero_one]
  rfl

/-- Edge loops generate the fundamental group. -/
theorem closure_edgeLoop_eq_top [LocallyPathConnectedSpace X] {R : Set X} {N : ι → Set X}
    (hN : ∀ i, IsOpen (N i)) (hcov : ∀ x, ∃ i, x ∈ N i) (hR : IsPathConnected R) (hdense : Dense R)
    {x₀ : X} (hx₀ : x₀ ∈ R) :
    Subgroup.closure {γ : FundamentalGroup X x₀ | ∃ i a b, IsEdgeLoop R (N i) a b γ} = ⊤ := by
  set S := Subgroup.closure {γ : FundamentalGroup X x₀ | ∃ i a b, IsEdgeLoop R (N i) a b γ}
  refine eq_top_iff.2 fun g _ => ?_
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨t, ht₀, htmono, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' N i) (fun i => (hN i).preimage γ.continuous)
    fun s _ => mem_iUnion.2 (hcov (γ s))
  choose j hj using hsub
  let J : ℕ → Set X := fun k => N (j (k - 1)) ∩ N (j k)
  have hJ : ∀ k, IsOpen (J k) := fun k => (hN _).inter (hN _)
  have hq : ∀ k, γ (t k) ∈ J k := fun k => by
    refine ⟨?_, hj k ⟨le_rfl, htmono (Nat.le_succ k)⟩⟩
    rcases k with _ | k
    · exact hj 0 ⟨le_rfl, htmono (Nat.le_succ 0)⟩
    · exact hj k ⟨htmono (Nat.le_succ k), le_rfl⟩
  have hback : ∀ k, ∃ (r : X) (s : Path (γ (t k)) r) (ρ : Path r x₀),
      range s ⊆ J k ∧ range ρ ⊆ R := fun k => by
    obtain ⟨r, hr, hrR⟩ := hdense.inter_open_nonempty _ ((hJ k).pathComponentIn (γ (t k)))
      ⟨_, mem_pathComponentIn_self (hq k)⟩
    exact ⟨r, (show JoinedIn (J k) (γ (t k)) r from hr).somePath,
      (hR.joinedIn r hrR x₀ hx₀).somePath, range_subset_iff.2 (JoinedIn.somePath_mem _),
      range_subset_iff.2 (JoinedIn.somePath_mem _)⟩
  choose r s ρ hs hρ using hback
  -- the loop out along `γ` up to the `k`-th point and back
  let back : ∀ k, Path (γ (t k)) x₀ := fun k => (s k).trans (ρ k)
  let head : ℕ → Path x₀ x₀ := fun k =>
    (((γ.subpath 0 (t k)).cast γ.source.symm rfl).trans (back k))
  have hedge : ∀ k, FundamentalGroup.fromPath (mk ((((ρ k).symm).trans
      (((s k).symm.trans (γ.subpath (t k) (t (k + 1)))).trans (s (k + 1)))).trans
        (ρ (k + 1)))) ∈ S := by
    refine fun k => Subgroup.subset_closure ⟨j k, _, _, _, _, _, ?_, ?_, hρ (k + 1), rfl⟩
    · rw [Path.symm_range]; exact hρ k
    · rw [Path.trans_range, Path.trans_range, Path.symm_range, Path.range_subpath, union_subset_iff,
        union_subset_iff]
      refine ⟨⟨(hs k).trans inter_subset_right, ?_⟩, (hs (k + 1)).trans inter_subset_left⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hj k (uIcc_of_le (htmono (Nat.le_succ k)) ▸ hu)
  have hhead : ∀ k, FundamentalGroup.fromPath (mk (head k)) ∈ S := by
    intro k
    induction k with
    | zero =>
      refine Subgroup.subset_closure ⟨j 0, x₀, r 0, Path.refl x₀,
        ((γ.subpath 0 (t 0)).cast γ.source.symm rfl).trans (s 0), ρ 0, ?_, ?_, hρ 0, ?_⟩
      · simpa using hx₀
      · rw [Path.trans_range, union_subset_iff, Path.cast_coe, Path.range_subpath]
        refine ⟨?_, (hs 0).trans inter_subset_right⟩
        rintro _ ⟨u, hu, rfl⟩
        obtain rfl : u = t 0 := by
          rw [ht₀] at hu ⊢
          simpa using hu
        exact (hq 0).2
      · simp only [head, back, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
          Path.Homotopic.Quotient.trans_assoc]
    | succ k ih =>
      have hsplit : mk ((γ.subpath 0 (t (k + 1))).cast γ.source.symm rfl) =
          (mk ((γ.subpath 0 (t k)).cast γ.source.symm rfl)).trans
            (mk (γ.subpath (t k) (t (k + 1)))) := by
        rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨((Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm).pathCast
          γ.source.symm rfl⟩
      have := S.mul_mem (hedge k) ih
      rw [FundamentalGroup.mul_def] at this
      convert this using 1
      simp only [head, back, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        hsplit, Path.Homotopic.Quotient.trans_assoc]
      simp only [← Path.Homotopic.Quotient.trans_assoc]
      simp [Path.Homotopic.Quotient.trans_assoc]
  -- the way back from the last point is itself an edge loop
  have hlast : FundamentalGroup.fromPath (mk ((back n).cast
      ((congrArg γ (hn n le_rfl)).trans γ.target).symm rfl)) ∈ S := by
    refine Subgroup.subset_closure ⟨j n, x₀, r n, Path.refl x₀,
      (s n).cast ((congrArg γ (hn n le_rfl)).trans γ.target).symm rfl, ρ n, ?_, ?_, hρ n, ?_⟩
    · simpa using hx₀
    · exact (hs n).trans inter_subset_right
    · simp only [back, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans]
      rfl
  have h := S.mul_mem (S.inv_mem hlast) (hhead n)
  rwa [FundamentalGroup.inv_def, FundamentalGroup.mul_def,
    ← mk_eq_subpath_trans γ (hn n le_rfl) (back n)] at h

/-- Labels of the cut pieces that agree up to locally constant factors give an action of the
fundamental group, by the monodromy of the covering glued from them; the cut may separate. -/
theorem exists_perm_of_cut {R : Set X} {N : ι → Set X}
    (hN : ∀ i, IsOpen (N i)) (hcov : ∀ x, ∃ i, x ∈ N i) (hdense : Dense R)
    (i₀ : ι) (hi₀ : N i₀ = R) (f : ι → X → G) (hf₀ : ∀ r, f i₀ r = 1)
    (hf : ∀ i j, ∀ p ∈ N i ∩ N j, ∃ c, ∀ᶠ r in 𝓝[R] p, (f i r)⁻¹ * f j r = c)
    {x₀ : X} (hx₀ : x₀ ∈ R) :
    ∃ m : FundamentalGroup X x₀ →* Equiv.Perm G, ∀ i a b γ, IsEdgeLoop R (N i) a b γ →
      m γ = Equiv.mulRight (f i b * (f i a)⁻¹)⁻¹ := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hne : ∀ p, (𝓝[R] p).NeBot := fun p => mem_closure_iff_nhdsWithin_neBot.1 (hdense p)
  let c : ι → ι → X → G := fun i j p =>
    if h : p ∈ N i ∩ N j then (hf i j p h).choose else 1
  have hc : ∀ i j, ∀ p ∈ N i ∩ N j, ∀ᶠ r in 𝓝[R] p, (f i r)⁻¹ * f j r = c i j p :=
    fun i j p hp => by simpa only [c, dif_pos hp] using (hf i j p hp).choose_spec
  have hc_eq : ∀ i j, ∀ p ∈ N i ∩ N j, ∀ g, (∀ᶠ r in 𝓝[R] p, (f i r)⁻¹ * f j r = g) →
      c i j p = g := fun i j p hp g hg => by
    have := hne p
    obtain ⟨r, h₁, h₂⟩ := ((hc i j p hp).and hg).exists
    exact h₁.symm.trans h₂
  have hloc : ∀ i j, ∀ p ∈ N i ∩ N j, ∀ᶠ q in 𝓝 p, c i j q = c i j p := fun i j p hp => by
    filter_upwards [((hN i).inter (hN j)).mem_nhds hp,
      eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 (hc i j p hp))] with q hq h
    exact hc_eq i j q hq _ (eventually_nhdsWithin_iff.2 h)
  let idx : X → ι := fun x => if x ∈ R then i₀ else (hcov x).choose
  have hidx : ∀ x, x ∈ N (idx x) := fun x => by
    by_cases h : x ∈ R
    · simpa only [idx, if_pos h, hi₀] using h
    · simpa only [idx, if_neg h] using (hcov x).choose_spec
  let Z : FiberBundleCore ι X G :=
    { baseSet := N
      isOpen_baseSet := hN
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j p g => g * c i j p
      coordChange_self := fun i p hp g => by
        rw [hc_eq i i p ⟨hp, hp⟩ 1 (Eventually.of_forall fun r => inv_mul_cancel _), mul_one]
      continuousOn_coordChange := fun i j => by
        rintro ⟨p, g⟩ ⟨hp, -⟩
        refine (continuousAt_const (y := g * c i j p)).congr ?_ |>.continuousWithinAt
        filter_upwards [continuous_fst.continuousAt.eventually (hloc i j p hp),
          continuous_snd.continuousAt.eventually
            (show ∀ᶠ g' in 𝓝 g, g' = g by simp [nhds_discrete])] with q h₁ h₂
        rw [h₁, h₂]
      coordChange_comp := fun i j k p hp g => by
        have := hne p
        obtain ⟨r, h₁, h₂, h₃⟩ := ((hc i j p hp.1).and ((hc j k p ⟨hp.1.2, hp.2⟩).and
          (hc i k p ⟨hp.1.1, hp.2⟩))).exists
        rw [mul_assoc, ← h₁, ← h₂, ← h₃, mul_assoc, mul_inv_cancel_left] }
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) := FiberBundle.isCoveringMap
  let φ : G ≃ (Bundle.TotalSpace.proj : Z.TotalSpace → X) ⁻¹' {x₀} :=
    { toFun := fun g => ⟨⟨x₀, g⟩, rfl⟩
      invFun := fun e => e.1.2
      left_inv := fun g => rfl
      right_inv := by rintro ⟨⟨x, g⟩, rfl⟩; rfl }
  -- the lift of a path that stays in one member of the cover
  have hseg : ∀ i (a b : X) (p : Path a b), range p ⊆ N i → ∀ (l : G),
      cov.monodromy (mk p) ⟨⟨a, l * c i (idx a) a⟩, rfl⟩ = ⟨⟨b, l * c i (idx b) b⟩, rfl⟩ := by
    intro i a b p hp l
    let Γ : Path (⟨a, l * c i (idx a) a⟩ : Z.TotalSpace) ⟨b, l * c i (idx b) b⟩ :=
      { toFun := fun u => (Z.localTriv i).toOpenPartialHomeomorph.symm (p u, l)
        continuous_toFun :=
          ((Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
          (p.continuous.prodMk continuous_const) fun u => by
            exact (Z.localTriv i).mem_target.2 (mem_of_range hp u))
        source' := by simp [FiberBundleCore.localTriv_symm_apply, Z]
        target' := by simp [FiberBundleCore.localTriv_symm_apply, Z] }
    refine cov.monodromy_eq_of_map_eq (mk Γ) ?_
    rw [← Path.Homotopic.Quotient.mk_map]
    exact congrArg mk (Path.ext (funext fun u => rfl))
  have hRidx : ∀ q ∈ R, idx q = i₀ := fun q hq => if_pos hq
  have hci₀ : ∀ i, ∀ q ∈ N i ∩ R, c i i₀ q = (f i q)⁻¹ := fun i q hq => by
    have hq' : q ∈ N i ∩ N i₀ := hi₀.symm ▸ hq
    have := mem_of_mem_nhds (eventually_nhdsWithin_iff.1 (hc i i₀ q hq')) hq.2
    simpa [hf₀] using this.symm
  have hedge : ∀ i a b γ, IsEdgeLoop R (N i) a b γ → ∀ g,
      φ.symm (cov.monodromy γ (φ g)) = g * (f i b * (f i a)⁻¹)⁻¹ := by
    intro i a b γ hγ g
    have ha := hγ.left_mem
    have hb := hγ.right_mem
    obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := hγ
    have h₁ : cov.monodromy (mk pa) ⟨⟨x₀, g⟩, rfl⟩ = ⟨⟨a, g⟩, rfl⟩ := by
      have := hseg i₀ x₀ a pa (hi₀.symm ▸ hpa) g
      simpa [hRidx x₀ hx₀, hRidx a ha.2, hci₀ i₀ x₀ ⟨hi₀.symm ▸ hx₀, hx₀⟩,
        hci₀ i₀ a ⟨hi₀.symm ▸ ha.2, ha.2⟩, hf₀] using this
    have h₂ : cov.monodromy (mk p) ⟨⟨a, g⟩, rfl⟩ = ⟨⟨b, g * f i a * (f i b)⁻¹⟩, rfl⟩ := by
      have := hseg i a b p hp (g * f i a)
      simpa [hRidx a ha.2, hRidx b hb.2, hci₀ i a ha, hci₀ i b hb] using this
    have h₃ : cov.monodromy (mk pb) ⟨⟨b, g * f i a * (f i b)⁻¹⟩, rfl⟩ =
        ⟨⟨x₀, g * f i a * (f i b)⁻¹⟩, rfl⟩ := by
      have := hseg i₀ b x₀ pb (hi₀.symm ▸ hpb) (g * f i a * (f i b)⁻¹)
      simpa [hRidx x₀ hx₀, hRidx b hb.2, hci₀ i₀ x₀ ⟨hi₀.symm ▸ hx₀, hx₀⟩,
        hci₀ i₀ b ⟨hi₀.symm ▸ hb.2, hb.2⟩, hf₀] using this
    simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.mk_trans,
      cov.monodromy_trans_apply]
    rw [show φ g = ⟨⟨x₀, g⟩, rfl⟩ from rfl, h₁, h₂, h₃, mul_inv_rev, inv_inv, ← mul_assoc]
    rfl
  let m : FundamentalGroup X x₀ →* Equiv.Perm G :=
    φ.symm.permCongrHom.toMonoidHom.comp (cov.monodromyPerm x₀)
  exact ⟨m, fun i a b γ hγ => Equiv.ext fun g => hedge i a b γ hγ g⟩

/-- Labels of the cut pieces that agree up to locally constant factors give a homomorphism. -/
theorem exists_hom_of_cut [LocallyPathConnectedSpace X] {R : Set X} {N : ι → Set X}
    (hN : ∀ i, IsOpen (N i)) (hcov : ∀ x, ∃ i, x ∈ N i) (hR : IsPathConnected R) (hdense : Dense R)
    (i₀ : ι) (hi₀ : N i₀ = R) (f : ι → X → G) (hf₀ : ∀ r, f i₀ r = 1)
    (hf : ∀ i j, ∀ p ∈ N i ∩ N j, ∃ c, ∀ᶠ r in 𝓝[R] p, (f i r)⁻¹ * f j r = c)
    {x₀ : X} (hx₀ : x₀ ∈ R) :
    ∃ ψ : FundamentalGroup X x₀ →* G,
      ∀ i a b γ, IsEdgeLoop R (N i) a b γ → ψ γ = f i b * (f i a)⁻¹ := by
  obtain ⟨m, hmem'⟩ := exists_perm_of_cut hN hcov hdense i₀ hi₀ f hf₀ hf hx₀
  let ρ : G →* Equiv.Perm G :=
    { toFun := fun x => Equiv.mulRight x⁻¹
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  have hρ : Function.Injective ρ := fun x y h => by
    have := congrArg (fun e : Equiv.Perm G => e 1) h
    simpa [ρ] using this
  have hmem : ∀ i a b γ, IsEdgeLoop R (N i) a b γ → m γ = ρ (f i b * (f i a)⁻¹) := hmem'
  have hrange : ∀ γ, m γ ∈ ρ.range := fun γ =>
    (Subgroup.closure_le (ρ.range.comap m)).2 (by
      rintro γ ⟨i, a, b, hγ⟩
      exact ⟨_, (hmem i a b γ hγ).symm⟩)
      (closure_edgeLoop_eq_top hN hcov hR hdense hx₀ ▸ Subgroup.mem_top γ)
  refine ⟨(MonoidHom.ofInjective hρ).symm.toMonoidHom.comp (m.codRestrict ρ.range hrange),
    fun i a b γ hγ => ?_⟩
  refine (MonoidHom.ofInjective hρ).symm_apply_eq.2 (Subtype.ext ?_)
  exact hmem i a b γ hγ

end Canon
