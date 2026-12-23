import Canon.Lemmas.ComplementaryLemmas.Clasper.TwistedEdge
import Canon.Topology.Knot.Clasper.Category

/-!
# Tests for clasper diagrams

* The arcs on the top and on the bottom side lie symmetrically.
* A single edge from top to bottom, straight or with half twists: one half twist turns it over, and
  then it is not equivalent to the straight edge.
* Strands are not turned over, and as many end on the top side as on the bottom side.
* Strands cross disk-leaves, always transversely: they do not touch a flat disk from above.
* The straight edge pasted to itself is the straight edge.
* Two edges that exchange their places.
-/

noncomputable section

namespace ComplementaryLemmas.ClasperCategory

open Set unitInterval ClasperDiagram Topology
open scoped Manifold ContDiff

variable {a b : List EndKind}

/-- The arcs on a side of the cube lie symmetrically about its middle. -/
theorem endArc_rev {n : ℕ} (z : ℝ) (i : Fin n) (t : I) :
    endArc n z i.rev (σ t) = (1 - (endArc n z i t).1, 1 / 2, z) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have hi : ((i.rev : ℕ) : ℝ) = n - i - 1 := by
    rw [Fin.val_rev, Nat.cast_sub i.2, Nat.cast_succ]
    ring
  refine Prod.ext ?_ rfl
  show (((i.rev : ℕ) : ℝ) + 1 / 4 + (σ t : ℝ) / 2) / n = 1 - ((i : ℝ) + 1 / 4 + t / 2) / n
  rw [hi, coe_symm_eq]
  field_simp
  ring

/-- A single edge from the top to the bottom side may carry a half twist: then it arrives at the
bottom side turned over. -/
theorem exists_halfTwisted : ∃ (D : ClasperDiagram [.edge] [.edge]) (e : D.Edge),
    (∀ t, (D.band e).toFun (0, t) = endArc 1 1 0 t) ∧
      ∀ t, (D.band e).toFun (1, t) = endArc 1 0 0 (σ t) :=
  ⟨TwistedEdge.diagram 1, (), TwistedEdge.band_zero 1, fun t =>
    (TwistedEdge.band_one 1 t).trans (by simp)⟩

/-- A strand of a link arrives at the bottom side in the direction in which it leaves the top
side. -/
theorem strand_direction (D : ClasperDiagram a b) (e : D.Edge) (he : D.sort e = .strand) :
    ∃ (i : Fin a.length) (j : Fin b.length),
      (∀ t, (D.band e).toFun (0, t) = endArc a.length 1 i t) ∧
        ∀ t, (D.band e).toFun (1, t) = endArc b.length 0 j t := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := D.strand_ends e he
  obtain ⟨-, r, hr, h⟩ := D.free_end e false _ hi
  obtain ⟨-, r', hr', h'⟩ := D.free_end e true _ hj
  obtain rfl : r = false := by simpa using hr he
  obtain rfl : r' = false := by simpa using hr' he
  exact ⟨i, j, h, h'⟩

/-- At most as many strands end on the top side as on the bottom side. -/
theorem card_strand_le (D : ClasperDiagram a b) :
    Nat.card {i // a.get i = .strand} ≤ Nat.card {j // b.get j = .strand} := by
  have h (i : {i // a.get i = .strand}) : ∃ (e : D.Edge) (j : {j // b.get j = .strand}),
      D.target (e, false) = .inr (.inl i.1) ∧ D.target (e, true) = .inr (.inr j.1) := by
    obtain ⟨⟨e, s⟩, hx, -⟩ := D.ends_unique (.inl i.1)
    have he : D.sort e = .strand := (D.free_end e s _ hx).1.symm.trans i.2
    obtain ⟨-, j, hj⟩ := D.strand_ends e he
    cases s
    · exact ⟨e, ⟨j, (D.free_end e true _ hj).1.trans he⟩, hx, hj⟩
    · cases hx.symm.trans hj
  choose e j h₁ h₂ using h
  refine Nat.card_le_card_of_injective j fun i i' hij => ?_
  have := (D.ends_unique (.inr (j i).1)).unique (h₂ i) (hij ▸ h₂ i')
  have := (h₁ i).symm.trans ((Prod.mk.inj this).1 ▸ h₁ i')
  exact Subtype.ext (Sum.inl.inj (Sum.inr.inj this))

/-- As many strands end on the top side as on the bottom side. -/
theorem card_strand (D : ClasperDiagram a b) :
    Nat.card {i // a.get i = .strand} = Nat.card {j // b.get j = .strand} :=
  (card_strand_le D).antisymm (card_strand_le D.rotate)

/-- No diagram has a strand on the top side only. -/
theorem isEmpty_strand_edge : IsEmpty (ClasperDiagram [.strand] [.edge]) := by
  refine ⟨fun D => ?_⟩
  have h := card_strand D
  simp at h

/-- A leaf that hangs on the top side by its edge is a diagram. -/
theorem exists_leaf : ∃ (D : ClasperDiagram [.edge] []) (c : D.Constituent), D.kind c = .leaf :=
  ⟨leafDiagram [], (), rfl⟩

/-- The lines along a band have a velocity, which is not zero. -/
theorem exists_velocity (β : EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (p : I × I) :
    ∃ v ≠ 0, HasDerivWithinAt (fun s => β.toFun (projIcc 0 1 zero_le_one s, p.2)) v (Icc 0 1)
      p.1 := by
  have hβ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) β.toFun p :=
    β.contMDiff_toFun.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1)) (fun s : I => (s, p.2)) p.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : I => β.toFun (s, p.2)) p.1 :=
    hβ.comp p.1 hi
  refine ⟨_, fun h => ?_, (mdifferentiableWithinAt_comp_projIcc_iff.2
    hf).differentiableWithinAt.hasFDerivWithinAt.hasDerivWithinAt⟩
  rw [← mfderivWithin_eq_fderivWithin] at h
  have h := (mfderivWithin_comp_projIcc_one (w := p.1)).symm.trans h
  have hc : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : I => β.toFun (s, p.2)) p.1 = _ :=
    mfderiv_comp p.1 hβ hi
  rw [hc, mfderiv_prod_left] at h
  have h := β.mfderiv_injective p (h.trans (map_zero _).symm)
  have h1 : (1 : TangentSpace (𝓡∂ 1) p.1) = 0 := congrArg Prod.fst h
  have h2 := mfderiv_subtypeVal_Icc_one p.1
  rw [h1, map_zero] at h2
  exact zero_ne_one (α := ℝ) h2

/-- **Strands cross disk-leaves transversely.**  The velocity of a strand at a common point is not
tangent to the disk, however the disk is parametrised. -/
theorem velocity_notMem (D : ClasperDiagram a b) {e : D.Edge} (he : D.sort e = .strand)
    {c : D.Constituent} {p : I × I} {z : (D.kind c).model} (h : (D.band e).toFun p = D.piece c z)
    {v : ℝ × ℝ × ℝ} (hv : HasDerivWithinAt
      (fun s => (D.band e).toFun (projIcc 0 1 zero_le_one s, p.2)) v (Icc 0 1) p.1)
    {g : ℂ → ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g z) (hgc : ∀ w, D.piece c w = g w) :
    v ∉ range (fderiv ℝ g z) := by
  have hm := D.band_meets e p c z h
  rw [if_neg (by rw [he]; decide)] at hm
  obtain ⟨hk, hz, ht⟩ := hm
  rintro ⟨u, rfl⟩
  obtain ⟨v, hv₀, hv'⟩ := exists_velocity (D.band e) p
  obtain rfl := (uniqueDiffOn_Icc_zero_one _ p.1.2).eq_deriv _ hv' hv
  obtain ⟨r, hr, hr'⟩ : ∃ r ≠ 0, r ∈ tangentConeAt ℝ (Icc (0 : ℝ) 1) p.1 := by
    obtain ⟨y, hy, hp⟩ : ∃ y ∈ Icc (0 : ℝ) 1, y ≠ p.1 := by
      by_cases hp : (p.1 : ℝ) = 0
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [hp]; exact one_ne_zero⟩
      · exact ⟨0, left_mem_Icc.2 zero_le_one, Ne.symm hp⟩
    exact ⟨y - p.1, sub_ne_zero.2 hp, mem_tangentConeAt_of_segment_subset
      ((convex_Icc 0 1).segment_subset p.1.2 hy)⟩
  have h₁ : r • fderiv ℝ g z u ∈
      tangentConeAt ℝ (range fun s => (D.band e).toFun (s, p.2)) (D.piece c z) := by
    have := hv.hasFDerivWithinAt.mapsTo_tangent_cone hr'
    rw [projIcc_val, show (p.1, p.2) = p from rfl, h] at this
    refine tangentConeAt_mono ?_ this
    rintro _ ⟨s, -, rfl⟩
    exact mem_range_self _
  have h₂ : r • fderiv ℝ g z u ∈ tangentConeAt ℝ (range (D.piece c)) (D.piece c z) := by
    rw [← map_smul, hgc]
    have hn : (D.kind c).model ∈ 𝓝 (z : ℂ) := by
      refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) ?_
      rw [show (D.kind c).model = Metric.closedBall 0 1 by rw [hk]; rfl]
      exact Metric.ball_subset_closedBall
    refine tangentConeAt_mono ?_ (hg.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
      ((tangentConeAt_of_mem_nhds (𝕜 := ℝ) hn).ge (mem_univ _)))
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, hgc _⟩
  exact (smul_ne_zero hr hv₀) (ht ⟨h₁, h₂⟩)

/-- A strand does not touch a flat disk-leaf from above. -/
theorem not_touches (D : ClasperDiagram a b) {e : D.Edge} (he : D.sort e = .strand)
    {c : D.Constituent} {x : ℝ} (hc : ∀ z, (D.piece c z).2.2 = x) {p : I × I}
    {z : (D.kind c).model} (h : (D.band e).toFun p = D.piece c z) :
    ¬ ∀ᶠ s in 𝓝 p.1, x ≤ ((D.band e).toFun (s, p.2)).2.2 := by
  intro hs
  have hm := D.band_meets e p c z h
  rw [if_neg (by rw [he]; decide)] at hm
  obtain ⟨hk, hz, -⟩ := hm
  obtain ⟨U, hU, hsub, g, hg, hd, hgc⟩ := D.piece_smooth c
  have hgz : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds (hsub z.2))).differentiableAt (by simp)
  obtain ⟨v, -, hv⟩ := exists_velocity (D.band e) p
  refine velocity_notMem D he h hv hgz hgc ?_
  let H : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hH (u : ℂ) : H (fderiv ℝ g z u) = 0 := by
    have hc' : H ∘ g =ᶠ[𝓝 (z : ℂ)] fun _ => x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
      have hw' : w ∈ (D.kind c).model := by
        rw [show (D.kind c).model = Metric.closedBall 0 1 by rw [hk]; rfl]
        exact Metric.ball_subset_closedBall hw
      exact (congrArg H (hgc ⟨w, hw'⟩)).symm.trans (hc _)
    exact DFunLike.congr_fun ((H.hasFDerivAt.comp (z : ℂ) hgz.hasFDerivAt).unique
      ((hasFDerivAt_const x (z : ℂ)).congr_of_eventuallyEq hc')) u
  have hp : (p.1 : ℝ) ∈ Ioo 0 1 := by
    obtain ⟨i, j, h₀, h₁⟩ := strand_direction D e he
    have hi : (D.band e).toFun (p.1, p.2) ∈ interior cube := h ▸ D.piece_mem c z
    refine ⟨lt_of_le_of_ne p.1.2.1 fun h => ?_, lt_of_le_of_ne p.1.2.2 fun h => ?_⟩
    · rw [show p.1 = 0 from Subtype.ext h.symm, h₀] at hi
      exact TwistedEdge.notMem_interior (.inr rfl) hi
    · rw [show p.1 = 1 from Subtype.ext h, h₁] at hi
      exact TwistedEdge.notMem_interior (.inl rfl) hi
  have hv₂ : H v = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ ((H.hasFDerivAt.comp_hasDerivWithinAt (p.1 : ℝ)
      hv).hasDerivAt (Icc_mem_nhds hp.1 hp.2))
    have ht : Filter.Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝 p.1) (𝓝 p.1) := by
      have := (continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto (p.1 : ℝ)
      rwa [projIcc_val] at this
    filter_upwards [ht.eventually hs] with s hs
    show ((D.band e).toFun (projIcc 0 1 zero_le_one (p.1 : ℝ), p.2)).2.2 ≤ _
    rw [projIcc_val, show (p.1, p.2) = p from rfl, h, hc]
    exact hs
  let L : ℂ →ₗ[ℝ] ℝ × ℝ :=
    ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp (fderiv ℝ g z).toLinearMap
  have hL : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 fun u u' h => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact hd z z.2 (Prod.ext h₁ (Prod.ext h₂ ((hH u).trans (hH u').symm)))
  obtain ⟨u, hu⟩ := hL (v.1, v.2.1)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hu
  exact ⟨u, Prod.ext h₁ (Prod.ext h₂ ((hH u).trans hv₂.symm))⟩

/-- The derivative of a function that is constant on a set vanishes on the tangent directions of
this set. -/
theorem eq_zero_of_mem_tangentConeAt {S : Set (ℝ × ℝ × ℝ)} {x v : ℝ × ℝ × ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {f' : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) (hS : ∀ y ∈ S, f y = f x)
    (hv : v ∈ tangentConeAt ℝ S x) : f' v = 0 := by
  have h := tangentConeAt_mono (t := {f x}) (image_subset_iff.2 hS)
    (hf.hasFDerivWithinAt.mapsTo_tangent_cone hv)
  refine tangentConeAt_subset_zero ?_ h
  rw [accPt_principal_iff_nhdsWithin]
  simp

/-- A strand that runs through the middle of a horizontal disk crosses it transversely. -/
theorem transverse (k : Fin 1) (p : I × I) {S : Set (ℝ × ℝ × ℝ)} (hS : ∀ y ∈ S, y.2.2 = 1 / 2)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ S) (h : (throughBand 1 k k.2).toFun p = x) :
    tangentConeAt ℝ (range fun s => (throughBand 1 k k.2).toFun (s, p.2)) x ∩
      tangentConeAt ℝ S x ⊆ {0} := by
  rintro v ⟨hv, hv'⟩
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hZ : Z v = 0 :=
    eq_zero_of_mem_tangentConeAt Z.hasFDerivAt (fun y hy => (hS y hy).trans (hS x hx).symm) hv'
  have hY : Y v = 0 := by
    refine eq_zero_of_mem_tangentConeAt Y.hasFDerivAt ?_ hv
    rintro _ ⟨s, rfl⟩
    rw [← h]
    rfl
  let φ : ℝ → ℝ := fun z => throughX 1 k (1 - z) p.2
  have hφ : Differentiable ℝ φ := by
    have := contDiff_heightStep.differentiable (by simp)
    simp only [φ, throughX]
    fun_prop
  have hX := eq_zero_of_mem_tangentConeAt
    (X.hasFDerivAt.sub ((hφ (Z x)).hasDerivAt.comp_hasFDerivAt x Z.hasFDerivAt)) (by
      rintro _ ⟨s, rfl⟩
      rw [← h]
      simp [X, Z, φ, throughBand_apply]) hv
  have hX' : X v = 0 := by simpa [hZ] using hX
  exact Prod.ext hX' (Prod.ext hY hZ)

/-- A disk-leaf that hangs on the top side by its edge and is crossed by a strand. -/
def crossedLeaf : ClasperDiagram [.edge, .strand] [.strand] :=
  let D := leafDiagram [.strand]
  { Constituent := Unit
    kind := fun _ => .diskLeaf
    Edge := D.Edge
    sort := D.sort
    target := D.target
    piece := fun _ => ⟨fun z => leafDisk z, by unfold leafDisk; fun_prop⟩
    piece_tame := fun _ => ⟨⟨fun q => leafDisk q.1 + (0, 0, (q.2 : ℝ) - 1 / 2), by
        unfold leafDisk; fun_prop⟩, by
      rintro ⟨z, v⟩ ⟨z', v'⟩ h
      obtain ⟨h₁, h⟩ := Prod.mk.inj h
      obtain ⟨h₂, h₃⟩ := Prod.mk.inj h
      refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext ?_) <;>
        simp [leafDisk] at h₁ h₂ h₃ <;> linarith, fun z => by simp⟩
    piece_smooth := fun _ => ⟨univ, isOpen_univ, subset_univ _, leafDisk,
      leafDisk_smooth.1.contDiffOn, fun z _ => leafDisk_smooth.2 z, fun _ => rfl⟩
    band := D.band
    piece_injective := by
      rintro ⟨⟨⟩, z⟩ ⟨⟨⟩, z'⟩ h
      obtain ⟨h₁, h⟩ := Prod.mk.inj h
      obtain ⟨h₂, -⟩ := Prod.mk.inj h
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Complex.ext (by linarith) (by linarith))))
    band_injective := D.band_injective
    piece_mem := fun _ z => by
      have hz := mem_closedBall_zero_iff.1 z.2
      have h₁ := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans hz)
      have h₂ := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans hz)
      exact mem_interior_cube_of_mem_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩
    band_mem := D.band_mem
    end_mem := fun e s t c h => by
      obtain ⟨z, hz, h⟩ := D.end_mem e s t c h
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hz, h⟩
    free_end := D.free_end
    ends_unique := D.ends_unique
    strand_ends := D.strand_ends
    band_meets := fun e p c z h => by
      rcases e with _ | k
      · refine .inr ⟨Subtype.ext ?_, rfl⟩
        have h : 1 - (p.1 : ℝ) / 2 = 1 / 2 := congrArg (fun x => x.2.2) h
        show (p.1 : ℝ) = 1
        linarith
      · rw [if_neg (by rw [show D.sort (some k) = .strand by fin_cases k; rfl]; decide)]
        refine ⟨rfl, ?_, transverse k p ?_ (mem_range_self z) h⟩
        · by_contra hz
          have hz : 1 ≤ ‖(z : ℂ)‖ := not_lt.1 hz
          have := D.band_meets (some k) p c ⟨z, by linarith, mem_closedBall_zero_iff.1 z.2⟩ h
          simp [D, leafDiagram] at this
        · rintro _ ⟨w, rfl⟩
          rfl
    card_ends := D.card_ends
    output := fun c => absurd c.2 (by simp)
    target_output := fun c => absurd c.2 (by simp)
    vertical := by
      obtain ⟨ε, hε, h₁, h₂, h₃, -⟩ := D.vertical
      exact ⟨ε, hε, h₁, h₂, fun c _ => h₃ c ⟨1, by norm_num, by norm_num⟩, nofun⟩ }

/-- A strand can cross a disk-leaf. -/
theorem exists_crossed_diskLeaf : ∃ (D : ClasperDiagram [.edge, .strand] [.strand]) (e : D.Edge)
    (p : I × I) (c : D.Constituent) (z : (D.kind c).model),
    D.kind c = .diskLeaf ∧ D.sort e = .strand ∧ (D.band e).toFun p = D.piece c z := by
  have h : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  refine ⟨crossedLeaf, some 0, (⟨1 / 2, h⟩, ⟨1 / 2, h⟩), (),
    ⟨5 / 64, mem_closedBall_zero_iff.2 (by norm_num)⟩, rfl, rfl, ?_⟩
  refine (throughBand_apply zero_lt_one (⟨1 / 2, h⟩, ⟨1 / 2, h⟩)).trans
    (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show throughX 1 0 (1 / 2) (1 / 2) = 1 / 2 + 2 / 5 * (5 / 64 : ℂ).re
    rw [throughX, heightStep_half]
    norm_num
  · show (1 / 2 : ℝ) = 1 / 2 + 1 / 5 * (5 / 64 : ℂ).im
    norm_num
  · show (1 - 1 / 2 : ℝ) = 1 / 2
    norm_num

/-- The single edge without half twists consists of vertical segments. -/
theorem isVertical : (TwistedEdge.diagram 0).IsVertical := by
  refine ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty), fun e =>
    ⟨⟨fun t => (1 / 4 + t / 2, 1 / 2, 1), fun t => (1 / 4 + t / 2, 1 / 2, 0), fun p => ?_⟩,
      0, rfl, rfl⟩⟩
  refine (TwistedEdge.band_apply 0 p).trans (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [TwistedEdge.turned, TwistedEdge.angle] <;> ring

/-- A band of vertical segments between the arcs on the two sides is a rectangle. -/
theorem range_band (D : ClasperDiagram [.edge] [.edge]) (hD : D.IsVertical) (e : D.Edge) :
    range (D.band e).toFun = Icc (1 / 4) (3 / 4) ×ˢ {1 / 2} ×ˢ Icc 0 1 := by
  obtain ⟨-, -, hE⟩ := hD
  obtain ⟨⟨u, v, huv⟩, i, h₀, h₁⟩ := hE e
  obtain ⟨-, r, -, hr⟩ := D.free_end e false _ h₀
  obtain ⟨-, r', -, hr'⟩ := D.free_end e true _ h₁
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
  have hu (t : I) : u t = endArc 1 1 0 (if r then σ t else t) := by
    simpa using (huv (0, t)).symm.trans (hr t)
  have hv (t : I) : v t = endArc 1 0 0 (if r' then σ t else t) := by
    simpa using (huv (1, t)).symm.trans (hr' t)
  obtain rfl : r' = r := by
    by_contra h
    have h := (D.band e).isEmbedding.injective (a₁ := (⟨1 / 2, by norm_num, by norm_num⟩, 0))
      (a₂ := (⟨1 / 2, by norm_num, by norm_num⟩, 1)) (by
        rw [huv, huv, hu, hv, hu, hv]
        cases r <;> cases r' <;> simp [endArc] at h ⊢ <;> norm_num)
    exact zero_ne_one (Prod.mk.inj h).2
  have hb (p : I × I) : (D.band e).toFun p =
      (1 / 4 + ((if r' then σ p.2 else p.2 : I) : ℝ) / 2, 1 / 2, (1 : ℝ) - p.1) := by
    rw [huv, hu, hv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endArc] <;> ring
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    rw [hb]
    obtain ⟨h₀, h₁⟩ := (if r' then σ p.2 else p.2 : I).2
    exact ⟨⟨by linarith, by linarith⟩, rfl, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
  · rintro ⟨x, y, z⟩ ⟨⟨hx, hx'⟩, rfl, hz, hz'⟩
    dsimp only at hx hx' hz hz'
    let t : I := ⟨2 * x - 1 / 2, by linarith, by linarith⟩
    refine ⟨(⟨1 - z, by linarith, by linarith⟩, if r' then σ t else t), ?_⟩
    rw [hb]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · cases r' <;> simp [t] <;> ring
    · simp

/-- The parts of a vertical diagram of one edge. -/
theorem part_of_isVertical (D : ClasperDiagram [.edge] [.edge]) (hD : D.IsVertical) (q : Part) :
    D.part q = {x | q = .band .edge ∧ x ∈ Icc (1 / 4) (3 / 4) ×ˢ {1 / 2} ×ˢ Icc 0 1} := by
  have := hD.1
  have := hD.2.1
  have hs (e : D.Edge) : D.sort e = .edge := by
    obtain ⟨-, i, h, -⟩ := hD.2.2 e
    exact (D.free_end e false _ h).1.symm.trans (by simp)
  obtain ⟨⟨e, s⟩, -, -⟩ := D.ends_unique (.inl 0)
  have : Nonempty D.Edge := ⟨e⟩
  rcases q with k | k | _
  · simp [part]
  · cases k
    · simp only [part, hs, range_band D hD, iUnion_const, iUnion_of_empty,
        union_empty, true_and]
      rfl
    · simp [part, hs]
  · simp [part]

/-- The straight edge pasted to itself is the straight edge. -/
theorem exists_isPasting :
    ∃ D : ClasperDiagram [.edge] [.edge], D.IsVertical ∧ D.IsPasting D D := by
  refine ⟨TwistedEdge.diagram 0, isVertical, fun q => ?_⟩
  rw [part_of_isVertical _ isVertical]
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨hq, hx, hy, hz⟩
    rcases le_total (1 / 2) z with h | h
    · exact .inl ⟨(x, y, 2 * z - 1), ⟨hq, hx, hy, by constructor <;> linarith [hz.2]⟩, by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show (1 + (2 * z - 1)) / 2 = z
        ring⟩
    · exact .inr ⟨(x, y, 2 * z), ⟨hq, hx, hy, by constructor <;> linarith [hz.1]⟩, by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show 2 * z / 2 = z
        ring⟩
  · rintro (⟨p, ⟨hq, hx, hy, hz⟩, h⟩ | ⟨p, ⟨hq, hx, hy, hz⟩, h⟩) <;> rw [← h]
    · exact ⟨hq, hx, hy, by constructor <;> dsimp only <;> linarith [hz.1, hz.2]⟩
    · exact ⟨hq, hx, hy, by constructor <;> dsimp only <;> linarith [hz.1, hz.2]⟩

/-- An edge with a half twist is not equivalent to a vertical one. -/
theorem not_equivalent_of_isVertical (D : ClasperDiagram [.edge] [.edge]) (hD : D.IsVertical) :
    ¬ (TwistedEdge.diagram 1).Equivalent D := fun h => by
  have hp : D.part = (TwistedEdge.diagram 0).part := funext fun q =>
    (part_of_isVertical D hD q).trans (part_of_isVertical _ isVertical q).symm
  rw [Equivalent, hp] at h
  exact TwistedEdge.not_equivalent (by decide) h

/-- The map of the plane for the `i`-th of two edges that exchange their places: the first passes
behind the second. -/
def crossingMap (i : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((i + 1 / 4 + q.2 / 2) / 2 + (1 / 2 - i) * heightStep q.1,
    1 / 2 + (1 - 2 * i) * (heightStep q.1 * (1 - heightStep q.1)), 1 - q.1)

/-- The two edges do not meet each other or themselves. -/
theorem crossingMap_injective :
    Function.Injective fun x : Fin 2 × I × I => crossingMap x.1 (x.2.1, x.2.2) := by
  rintro ⟨i, s, t⟩ ⟨i', s', t'⟩ h
  obtain ⟨hx, h⟩ := Prod.mk.inj h
  obtain ⟨hy, hz⟩ := Prod.mk.inj h
  obtain rfl : s = s' := Subtype.ext (by dsimp only at hz; linarith)
  have h0 := t.2.1
  have h1 := t.2.2
  have h0' := t'.2.1
  have h1' := t'.2.2
  have hh := heightStep_mem s
  dsimp only at hx hy
  set c := heightStep s
  fin_cases i <;> fin_cases i' <;> norm_num at hx hy ⊢
  · exact Subtype.ext (by linarith)
  · have : c * (1 - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> nlinarith
  · have : c * (1 - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> nlinarith
  · exact Subtype.ext (by linarith)

/-- The two edges are smooth. -/
theorem contDiff_crossingMap (i : Fin 2) : ContDiff ℝ ∞ (crossingMap i) := by
  have := contDiff_heightStep
  unfold crossingMap
  fun_prop

/-- The two edges are immersed. -/
theorem fderiv_crossingMap_injective (i : Fin 2) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (crossingMap i) q) := by
  refine SmoothBandKit.fderiv_injective_of_height _ _
    ((contDiff_crossingMap i).differentiable (by simp) q) (-1) 1 (by norm_num)
    (fun q => by simp only [crossingMap]; ring) (1 / 4) (by norm_num) ?_
  have h := SmoothBandKit.hasDerivAt_of_affine (fun t : ℝ => (crossingMap i (q.1, t)).1)
    (fun t => by simp only [crossingMap]; ring) q.2
  convert h using 1
  simp only [crossingMap]
  ring

/-- The two edges as bands. -/
def crossingBand (i : Fin 2) : EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  SmoothBandKit.ofPlaneMap (crossingMap i) (fun _ => (contDiff_crossingMap i).contDiffAt)
    (fun _ => fderiv_crossingMap_injective i _)
    fun p q h => (Prod.mk.inj (crossingMap_injective (a₁ := (i, p)) (a₂ := (i, q)) h)).2

/-- The points of the two edges. -/
theorem crossingBand_apply (i : Fin 2) (p : I × I) :
    (crossingBand i).toFun p = crossingMap i (p.1, p.2) := rfl

/-- Two edges that exchange their places, the first behind the second. -/
def crossing : ClasperDiagram ([.edge] ++ [.edge]) ([.edge] ++ [.edge]) where
  Constituent := Empty
  kind := Empty.elim
  Edge := Fin 2
  sort _ := .edge
  target x := .inr (if x.2 then .inr x.1.rev else .inl x.1)
  piece c := c.elim
  piece_tame c := c.elim
  piece_smooth c := c.elim
  band := crossingBand
  piece_injective x := x.1.elim
  band_injective := crossingMap_injective
  piece_mem c := c.elim
  band_mem i p := by
    have h0 := p.2.2.1
    have h1 := p.2.2.2
    obtain ⟨hc, hc'⟩ := heightStep_mem p.1
    have hx : (crossingMap i (p.1, p.2)).1 ∈ Ioo (0 : ℝ) 1 := by
      simp only [crossingMap]
      fin_cases i <;> norm_num <;> constructor <;> linarith
    have hy : (crossingMap i (p.1, p.2)).2.1 ∈ Ioo (0 : ℝ) 1 := by
      simp only [crossingMap]
      fin_cases i <;> norm_num <;> constructor <;> nlinarith [sq_nonneg (heightStep p.1 - 1 / 2)]
    rw [crossingBand_apply]
    exact ⟨mem_cube_of_mem_Icc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩,
      fun h => mem_interior_cube_of_mem_Ioo hx hy ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  end_mem _ _ _ c := c.elim
  free_end i s j h := by
    obtain rfl := Sum.inr.inj h
    refine ⟨by fin_cases i <;> cases s <;> rfl, false, fun h => absurd h (by decide), fun t => ?_⟩
    cases s <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases i <;>
      simp [crossingBand_apply, crossingMap, endArc, heightStep_zero, heightStep_one] <;> ring
  ends_unique := by
    rintro (i | i)
    · refine ⟨(i, false), rfl, ?_⟩
      rintro ⟨j, _ | _⟩ h <;> simp at h ⊢
      exact h
    · refine ⟨(i.rev, true), by simp, ?_⟩
      rintro ⟨j, _ | _⟩ h <;> simp at h ⊢
      rw [← h, Fin.rev_rev]
  strand_ends _ h := absurd h (by decide)
  band_meets _ _ c := c.elim
  card_ends c := c.elim
  output c := c.1.elim
  target_output c := c.1.elim
  vertical := by
    refine ⟨1 / 4, by norm_num, fun i p h => ⟨0, ?_⟩, fun i p h => ⟨1, ?_⟩, fun c => c.elim,
      fun l => by cases l⟩
    · have h : 1 - 1 / 4 < 1 - (p.1 : ℝ) := h
      rw [crossingBand_apply, crossingBand_apply]
      simp [crossingMap, heightStep_zero, heightStep_of_le (by linarith : (p.1 : ℝ) ≤ 1 / 4)]
    · have h : 1 - (p.1 : ℝ) < 1 / 4 := h
      rw [crossingBand_apply, crossingBand_apply]
      simp [crossingMap, heightStep_one, heightStep_of_ge (by linarith : 3 / 4 ≤ (p.1 : ℝ))]

/-- Two edges can exchange their places, and this is their positive crossing. -/
theorem isCrossing : IsCrossing (a := [.edge]) (b := [.edge]) crossing := by
  refine ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty), 1 / 4, by norm_num,
    by norm_num, fun (i : Fin 2) => ?_⟩
  refine ⟨⟨fun t => (((i : ℝ) + 1 / 4 + t / 2) / 2, 1 / 2),
    fun t => (((i : ℝ) + 1 / 4 + t / 2) / 2 + (1 / 2 - i), 1 / 2), fun t t' => by ring,
    fun p => ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩⟩, i, i.rev, rfl, rfl, ?_⟩
  · have h : 1 - 1 / 4 ≤ 1 - (p.1 : ℝ) := h
    show ((crossingMap i (p.1, p.2)).1, (crossingMap i (p.1, p.2)).2.1) = _
    simp [crossingMap, heightStep_of_le (by linarith : (p.1 : ℝ) ≤ 1 / 4)]
  · have h : 1 - (p.1 : ℝ) ≤ 1 / 4 := h
    show ((crossingMap i (p.1, p.2)).1, (crossingMap i (p.1, p.2)).2.1) = _
    simp [crossingMap, heightStep_of_ge (by linarith : 3 / 4 ≤ (p.1 : ℝ))]
  · have h : (1 - 1 / 4 - (1 - (p.1 : ℝ))) / (1 - 2 * (1 / 4)) = 2 * p.1 - 1 / 2 := by ring
    show (i + 1 / 4 + (p.2 : ℝ) / 2) / 2 + (1 / 2 - i) * heightStep p.1 = _ + Real.smoothTransition
      ((1 - 1 / 4 - (1 - (p.1 : ℝ))) / (1 - 2 * (1 / 4))) * _
    rw [h, heightStep]
    ring
  · have h (p : I × I) : 0 ≤ heightStep p.1 * (1 - heightStep p.1) :=
      mul_nonneg (heightStep_mem p.1).1 (sub_nonneg.2 (heightStep_mem p.1).2)
    fin_cases i
    · refine .inl ⟨zero_lt_one, rfl, fun p => ?_⟩
      show 1 / 2 ≤ 1 / 2 + (1 - 2 * ((0 : ℕ) : ℝ)) * _
      have := h p
      norm_num
      exact this
    · refine .inr ⟨rfl, fun p => ?_⟩
      show 1 / 2 + (1 - 2 * ((1 : ℕ) : ℝ)) * _ ≤ 1 / 2
      have := h p
      norm_num
      exact this

end ComplementaryLemmas.ClasperCategory

end
