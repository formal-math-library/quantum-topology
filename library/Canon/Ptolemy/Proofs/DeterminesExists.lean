/-
A point of the Ptolemy variety determines one class of representations, wherever the cone points
lie.
-/
import Canon.Lemmas.Ptolemy.DecorationIndependence
import Canon.Lemmas.StatementNotions.Ptolemy.AvoidExcluded
import Canon.Ptolemy.Determines

/-!
# The representation determined by a point, cone points off the vertices allowed

For a finite ordered gluing and a homeomorphism onto a compact connected 3-manifold with
collapsed boundary every point of the Ptolemy variety determines a boundary-unipotent
representation, unique up to conjugation, and two points with conjugate representations have
the same signed sum of elements of their tetrahedra.

## Main results

* `Ptolemy.exists_determines_boundaryUnipotent`: existence.
* `Ptolemy.Determines.exists_conj`: uniqueness.
* `Ptolemy.Determines.sum_simplexElement_eq`: the sum depends only on the class.
-/

noncomputable section

open Set Filter Topology Matrix TetrahedralGluing
open scoped Manifold unitInterval

universe u v

namespace Ptolemy

section Fixed

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ} {y₀ : Y}

lemma transport_symm (T : PathTransport Y (SpecialLinearGroup (Fin n) ℂ)) {a b : Y}
    (γ : Path a b) : T.toFun γ.symm = (T.toFun γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← T.map_trans, T.map_homotopic ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, T.map_refl]

/-- The value of the representation of a path transport at an inverse. -/
lemma decorationRep_inv (T : PathTransport Y (SpecialLinearGroup (Fin n) ℂ))
    (q : FundamentalGroup Y y₀) :
    decorationRep T q⁻¹ = transport T (FundamentalGroup.toPath q) :=
  congrArg (fun r => transport T (FundamentalGroup.toPath r)) (inv_inv q)

/-- The representation of a path transport is unipotent on a subset if at each of its points the
transports round its loops fix a coset. -/
theorem isUnipotentOn_decorationRep_of_fixed (T : PathTransport Y (SpecialLinearGroup (Fin n) ℂ))
    {B : Set Y} (hfix : ∀ a : B, ∃ q : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
      ∀ α : Path a a, T.toFun (α.map continuous_subtype_val) • q = q) :
    FundamentalGroup.IsUnipotentOn B (decorationRep (y₀ := y₀) T) := by
  intro a γ
  obtain ⟨q, hq⟩ := hfix a
  refine ⟨((T.toFun γ)⁻¹ • q).out, fun z hz => ?_⟩
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hz
  induction w using Path.Homotopic.Quotient.ind with | mk α => ?_
  set p := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom
    (FundamentalGroup.map ⟨((↑) : B → Y), continuous_subtype_val⟩ a
      (Path.Homotopic.Quotient.mk α)) with hp
  have e : decorationRep T p =
      (T.toFun γ)⁻¹ * T.toFun (α.symm.map continuous_subtype_val) * T.toFun γ := by
    show transport T ((Path.Homotopic.Quotient.mk γ.symm).trans
      ((Path.Homotopic.Quotient.mk (α.map continuous_subtype_val)).trans
        (Path.Homotopic.Quotient.mk γ))).symm = _
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm]
    show T.toFun (γ.symm.trans ((α.map continuous_subtype_val).trans γ)).symm = _
    rw [transport_symm, T.map_trans, T.map_trans, transport_symm, ← Path.map_symm, transport_symm]
    group
  have hfix : decorationRep T p • ((T.toFun γ)⁻¹ • q) = (T.toFun γ)⁻¹ • q := by
    rw [e, ← mul_smul, mul_inv_cancel_right, mul_smul, hq α.symm]
  set x := ((T.toFun γ)⁻¹ • q).out
  rw [mul_assoc]
  refine QuotientGroup.eq.1 ?_
  show _ = decorationRep T p • (x : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
  rw [QuotientGroup.out_eq', hfix]

end Fixed

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] {τ : Type v} [Finite τ]
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M} {x₀ : M} {n : ℕ}

/-- The holonomy of frames fixes a coset on the loops of each boundary component: pushed off the
boundary these stay near the point of the component, a vertex or not. -/
private lemma exists_boundary_fixed
    (F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ)
      (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
    (T : PathTransport M (SpecialLinearGroup (Fin n) ℂ))
    (hT : ∀ {p q : ↥(g.excludedPoints h)ᶜ} (γ : Path p q),
      T.toFun (γ.map (g.excludedMap h).continuous) =
        F.primitives.hol (γ.map (g.inclExcluded h).continuous))
    (a : ↥((𝓡∂ 3).boundary M)) :
    ∃ q : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
      ∀ α : Path a a, T.toFun (α.map continuous_subtype_val) • q = q := by
  classical
  obtain ⟨-, k, hk0, hkb⟩ := exists_push_and_collar (M := M)
  have hclosed : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := 1) one_ne_zero
  have : CompactSpace ↥((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1 hclosed.isCompact
  have : LocallyConnectedSpace ↥((𝓡∂ 3).boundary M) := Manifold.locallyConnectedSpace_boundary
  -- the point over each boundary component
  let z : ↥((𝓡∂ 3).boundary M) → g.space := fun b => h.symm (Quot.mk _ b.1)
  have hconn : ∀ {b c : ↥((𝓡∂ 3).boundary M)}, c ∈ connectedComponent b → z c = z b := by
    intro b c hc
    refine congrArg h.symm (Quot.sound ⟨b.2, ?_⟩).symm
    rw [connectedComponentIn_eq_image b.2]
    exact ⟨c, hc, rfl⟩
  have hz : IsLocallyConstant z := (IsLocallyConstant.iff_eventually_eq z).2 fun b =>
    eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun _ => hconn
  -- a neighbourhood of each glued point
  let P : g.space → Prop := Quot.lift (fun z => ∃ i, 2 / 3 < (z.2 : Fin 4 → ℝ) i)
    fun x y ⟨a, _, _, hc⟩ => propext
      ⟨fun ⟨i, hi⟩ => ⟨g.vertexMap (x.1, a) i, (hc i).symm ▸ hi⟩,
        fun ⟨j, hj⟩ => ⟨(g.vertexMap (x.1, a)).symm j, by rwa [← hc, Equiv.apply_symm_apply]⟩⟩
  have hP : IsOpen {p | P p} := by
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    intro t
    have e : (Sigma.mk (β := fun _ : τ => ↥(stdSimplex ℝ (Fin 4))) t ⁻¹'
        (Quot.mk g.Glued ⁻¹' {p | P p})) =
        ⋃ i, {w : stdSimplex ℝ (Fin 4) | 2 / 3 < (w : Fin 4 → ℝ) i} := by ext w; simp [P]
    rw [e]
    exact isOpen_iUnion fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hV : IsOpen (g.idealVerticesᶜ : Set g.space) :=
    (isClosed_of_subset_idealVertices subset_rfl).isOpen_compl
  have hN : ∀ v : g.space, ∃ N : Set g.space, IsOpen N ∧ v ∈ N ∧
      ∀ p : ↥(g.idealVerticesᶜ), p.1 ∈ N →
        ∃ q : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
          ∀ β : Path p p, (∀ s, (β s).1 ∈ N) → F.primitives.hol β • q = q := by
    intro v
    by_cases hv : v ∈ g.idealVertices
    · refine ⟨{p | P p}, hP, ?_, fun p _ =>
        ⟨F.corner p, fun β hβ => F.hol_smul_corner β fun s => ?_⟩⟩
      · obtain ⟨⟨t, i⟩, rfl⟩ := hv
        exact ⟨i, show (2 : ℝ) / 3 < (Pi.single i 1 : Fin 4 → ℝ) i by norm_num⟩
      · obtain ⟨w, hw⟩ := g.idealMk_surjective (β s)
        have := hβ s
        rw [← hw] at this
        obtain ⟨i, hi⟩ := this
        exact ⟨w, i, hw, hi⟩
    · obtain ⟨x, hx⟩ := g.idealMk_surjective ⟨v, hv⟩
      obtain ⟨δ, hδ⟩ := exists_gap x.coord
      refine ⟨Subtype.val '' (FrameSystem.nearSet δ x),
        hV.isOpenMap_subtype_val _ (F.isOpen_nearSet hδ),
        ⟨⟨v, hv⟩, ⟨x, x, hx, rfl, close_self hδ.1 x⟩, rfl⟩, fun p _ =>
          ⟨((1 : SpecialLinearGroup (Fin n) ℂ) : SpecialLinearGroup (Fin n) ℂ ⧸ _),
            fun β hβ => ?_⟩⟩
      rw [F.primitives.hol_eq_of_forall_mem ⟨(x, δ), hδ⟩ β fun s => ?_, inv_mul_cancel, one_smul]
      obtain ⟨y, hy, he⟩ := hβ s
      exact Subtype.ext he ▸ hy
  choose N hNo hNv hNq using hN
  -- the push of the boundary off the vertices
  set D : Set M := (fun x => h.symm (Quot.mk _ x : BoundaryCollapse M)) ⁻¹' g.idealVertices \
    (𝓡∂ 3).boundary M
  let S : Set (↥((𝓡∂ 3).boundary M) × I) :=
    {p | h.symm (Quot.mk _ (k p)) ∈ N (z p.1)} \ k ⁻¹' D
  have hS : IsOpen S := by
    refine IsOpen.sdiff ?_ ((g.finite_interior_vertices h).isClosed.preimage k.continuous)
    rw [show {p : ↥((𝓡∂ 3).boundary M) × I | h.symm (Quot.mk _ (k p)) ∈ N (z p.1)} = ⋃ v,
      (Prod.fst ⁻¹' (z ⁻¹' {v})) ∩ (fun p => h.symm (Quot.mk _ (k p))) ⁻¹' N v by
        ext p; simp]
    exact isOpen_iUnion fun v => ((hz {v}).preimage continuous_fst).inter
      ((hNo v).preimage (h.symm.continuous.comp (continuous_quot_mk.comp k.continuous)))
  obtain ⟨U, V, -, hVo, hU, hV0, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥((𝓡∂ 3).boundary M))) (isCompact_singleton (x := (0 : I))) hS
    (fun p hp => by
      obtain ⟨b, s⟩ := p
      obtain rfl : s = 0 := hp.2
      refine ⟨?_, fun hD => hD.2 (by rw [hk0]; exact b.2)⟩
      show h.symm (Quot.mk _ (k (b, 0))) ∈ N (z b)
      rw [hk0]
      exact hNv _)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo 0 (hV0 rfl)
  let ε : I := ⟨min (r / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
  have hε : ε ≠ 0 := fun e => by
    have : min (r / 2) 1 = 0 := congrArg Subtype.val e
    linarith [lt_min (half_pos hr) one_pos]
  have hεV : ε ∈ V := hrV (by
    rw [Metric.mem_ball, Subtype.dist_eq]
    show dist (min (r / 2) 1) 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (by linarith) zero_le_one)]
    linarith [min_le_left (r / 2) 1])
  have hεS : ∀ b, (b, ε) ∈ S := fun b => hUV ⟨hU (mem_univ b), hεV⟩
  have hrange : ∀ b, k (b, ε) ∈ range (g.excludedMap h) := fun b => by
    rw [g.range_excludedMap h]
    exact fun hc => hc.elim (fun hb => hε (hkb b ε hb)) (hεS b).2
  let e := (g.isEmbedding_excludedMap h).toHomeomorph
  let push : C(↥((𝓡∂ 3).boundary M), ↥(g.excludedPoints h)ᶜ) :=
    ⟨fun b => e.symm ⟨k (b, ε), hrange b⟩, e.symm.continuous.comp
      ((k.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  have hpush : ∀ b, g.excludedMap h (push b) = k (b, ε) := fun b =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hmem : ∀ b, (push b).1 ∈ N (z b) := fun b => by
    rw [← h.symm_apply_apply (push b).1, ← g.mk_excludedMap h, hpush]
    exact (hεS b).1
  let sε : I → I := fun s =>
    ⟨(s : ℝ) * ε, mul_nonneg s.2.1 ε.2.1, mul_le_one₀ s.2.2 ε.2.1 ε.2.2⟩
  have hsε0 : sε 0 = 0 := Subtype.ext (by simp [sε])
  have hsε1 : sε 1 = ε := Subtype.ext (by simp [sε])
  let Φ : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((𝓡∂ 3).boundary M), M)).Homotopy
      ((g.excludedMap h).comp push) :=
    { toFun := fun p => k (p.2, sε p.1)
      continuous_toFun := k.continuous.comp (continuous_snd.prodMk (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const) _))
      map_zero_left := fun b => by
        show k (b, sε 0) = b.1
        rw [hsε0, hk0]
      map_one_left := fun b => by
        show k (b, sε 1) = g.excludedMap h (push b)
        rw [hsε1, hpush] }
  obtain ⟨q₀, hq₀⟩ := hNq (z a) (g.inclExcluded h (push a)) (hmem a)
  refine ⟨T.toFun (Φ.evalAt a) • q₀, fun α => ?_⟩
  have hnat := T.map_homotopic (Path.Homotopic.map_trans_evalAt Φ α)
  rw [T.map_trans, T.map_trans] at hnat
  have hβ : T.toFun (α.map ((g.excludedMap h).comp push).continuous) =
      F.primitives.hol ((α.map push.continuous).map (g.inclExcluded h).continuous) :=
    (T.toFun_congr _ _ fun _ => rfl).trans (hT (α.map push.continuous))
  rw [← mul_smul, show T.toFun (α.map continuous_subtype_val) * T.toFun (Φ.evalAt a) =
    T.toFun (Φ.evalAt a) * T.toFun (α.map ((g.excludedMap h).comp push).continuous) from hnat,
    hβ, mul_smul, hq₀ _ fun s => ?_]
  have hs : α s ∈ connectedComponent a :=
    (isPreconnected_range α.continuous).subset_connectedComponent ⟨0, α.source⟩ (mem_range_self s)
  rw [← hconn hs]
  exact hmem (α s)

variable [ConnectedSpace M]

/-- Every point of the variety determines a boundary-unipotent representation.

Route: the frames of the point have a holonomy off the vertices; restricted to the complement of
the excluded points it extends to a path transport of the manifold, whose representation it is. -/
theorem exists_determines_boundaryUnipotent (hord : g.IsOrdered) (h : g.space ≃ₜ BoundaryCollapse M)
    (x₀ : M) {c : τ → Index n → ℂ} (hc : c ∈ variety g n) :
    ∃ ρ, FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ ∧ Determines g h x₀ c ρ := by
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ x₀))
  obtain ⟨y, -, -, -, -, -, -, hy, -⟩ := g.exists_facePoint_avoid h (t, 0)
  let z₀ : ↥(g.excludedPoints h)ᶜ := ⟨_, hy⟩
  obtain ⟨T₀, F, d, hT₀, hrep, hgen, hco⟩ := exists_decoration
    (ι := ContinuousMap.id ↥(g.idealVerticesᶜ)) (y₀ := g.inclExcluded h z₀) hord
    (fun F => ⟨⟨F.primitives.hol, F.primitives.hol_trans, F.primitives.hol_eq_of_homotopic⟩,
      fun γ => congrArg F.primitives.hol (Path.ext rfl)⟩) hc
  let P : PathTransport ↥(g.excludedPoints h)ᶜ (SpecialLinearGroup (Fin n) ℂ) :=
    { toFun := fun γ => F.primitives.hol (γ.map (g.inclExcluded h).continuous)
      map_trans := fun γ γ' => by rw [Path.map_trans, F.primitives.hol_trans]
      map_homotopic := fun hγ => F.primitives.hol_eq_of_homotopic (hγ.map (g.inclExcluded h)) }
  obtain ⟨T, hT⟩ := g.exists_transport_complementMap_excluded_eq h P
  refine ⟨decorationRep T, isUnipotentOn_decorationRep_of_fixed T
    (exists_boundary_fixed F T hT), z₀, PathConnectedSpace.somePath _ x₀, ?_⟩
  set γ : Path (g.excludedMap h z₀) x₀ := PathConnectedSpace.somePath _ x₀
  have he : d.Equivalent (d.translate (T.toFun γ)⁻¹) := ⟨_, fun _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨d.translate (T.toFun γ)⁻¹, he.isGeneric_iff.2 hgen, he.hasCoordinates_iff.2 hco,
    fun p => ?_⟩
  show decorationRep T _ = (T.toFun γ)⁻¹ * d.rep _ * ((T.toFun γ)⁻¹)⁻¹
  rw [hrep]
  obtain ⟨q, rfl⟩ : ∃ q, q⁻¹ = p := ⟨p⁻¹, inv_inv p⟩
  induction q using Path.Homotopic.Quotient.ind with | mk a => ?_
  have h₀ : decorationRep T₀ (FundamentalGroup.map (g.inclExcluded h) z₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))⁻¹) =
      F.primitives.hol (a.map (g.inclExcluded h).continuous) := by
    rw [map_inv, decorationRep_inv]
    show T₀.toFun (a.map (g.inclExcluded h).continuous) = _
    exact (congrArg T₀.toFun (Path.ext rfl)).trans (hT₀ (a.map (g.inclExcluded h).continuous))
  refine Eq.trans ?_ (congrArg (fun u => (T.toFun γ)⁻¹ * u * (T.toFun γ)⁻¹⁻¹) h₀.symm)
  rw [inv_inv, ← show T.toFun (a.map (g.excludedMap h).continuous) =
    F.primitives.hol (a.map (g.inclExcluded h).continuous) from hT a, map_inv, map_inv]
  rw [decorationRep_inv]
  show T.toFun (γ.symm.trans ((a.map (g.excludedMap h).continuous).trans γ)) = _
  rw [T.map_trans, T.map_trans, transport_symm]
  group

/-- The complement of the vertices is path connected. -/
lemma pathConnectedSpace_compl_idealVertices (h : g.space ≃ₜ BoundaryCollapse M)
    (z₀ : ↥(g.excludedPoints h)ᶜ) : PathConnectedSpace ↥(g.idealVerticesᶜ) := by
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  have key : ∀ p, Joined (g.inclExcluded h z₀) p := fun p => by
    obtain ⟨w, rfl⟩ := g.idealMk_surjective p
    obtain ⟨y, -, hyt, -, -, -, -, hy, -⟩ := g.exists_facePoint_avoid h (w.1.1, 0)
    obtain ⟨γ, -⟩ := g.exists_map_complementMap_excluded_eq h z₀ ⟨_, hy⟩
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _))
    exact ⟨(γ.map (g.inclExcluded h).continuous).trans (g.segmentPath y w hyt)⟩
  exact ⟨⟨g.inclExcluded h z₀⟩, fun p q => (key p).symm.trans (key q)⟩

variable {c c' : τ → Index n → ℂ}
  {ρ ρ' : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ}

omit [IsManifold (𝓡∂ 3) 1 M] [ConnectedSpace M] in
/-- A determination may use any base point off the excluded points and any path from it. -/
lemma Determines.exists_at_base (hρ : Determines g h x₀ c ρ) (z₀ : ↥(g.excludedPoints h)ᶜ)
    (γ : Path (g.excludedMap h z₀) x₀) :
    ∃ d : DecoratedRepresentation g (ContinuousMap.id _) (g.inclExcluded h z₀) n,
      d.IsGeneric ∧ d.HasCoordinates c ∧
      ∀ p, ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (g.excludedMap h) z₀ p)) =
        d.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p) := by
  obtain ⟨z₁, γ', d', hgen', hco', hd'⟩ := hρ
  obtain ⟨η, hη⟩ := g.exists_map_complementMap_excluded_eq h z₀ z₁
    (Path.Homotopic.Quotient.mk (γ.trans γ'.symm))
  let ζ : Path ((ContinuousMap.id ↥(g.idealVerticesᶜ)) (g.inclExcluded h z₀))
      (g.inclExcluded h z₁) :=
    η.map (g.inclExcluded h).continuous
  refine ⟨d'.pullback ζ, DecoratedRepresentation.IsGeneric.pullback ζ hgen',
    DecoratedRepresentation.HasCoordinates.pullback ζ hco', fun p => ?_⟩
  have e1 : (η.map (g.excludedMap h).continuous).trans γ' |>.Homotopic γ := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_trans, hη, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_congr e1,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  refine (hd' _).trans (congrArg d'.rep ?_)
  refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ η p).trans (congrArg _ ?_)
  show FundamentalGroup.map (g.inclExcluded h) z₀ p =
    FundamentalGroup.map (ContinuousMap.id ↥(g.idealVerticesᶜ)) _
      (FundamentalGroup.map (g.inclExcluded h) z₀ p)
  generalize FundamentalGroup.map (g.inclExcluded h) z₀ p = r
  induction r using Path.Homotopic.Quotient.ind with | mk b => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

omit [IsManifold (𝓡∂ 3) 1 M] [ConnectedSpace M] in
/-- Two determinations may use one base point and one path. -/
private lemma exists_common_base (hρ : Determines g h x₀ c ρ) (hρ' : Determines g h x₀ c' ρ') :
    ∃ (z₀ : ↥(g.excludedPoints h)ᶜ) (γ : Path (g.excludedMap h z₀) x₀)
      (d d' : DecoratedRepresentation g (ContinuousMap.id _) (g.inclExcluded h z₀) n),
      d.HasCoordinates c ∧ d'.HasCoordinates c' ∧
      ∀ p, ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (g.excludedMap h) z₀ p)) =
            d.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p) ∧
        ρ' (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (g.excludedMap h) z₀ p)) =
            d'.rep (FundamentalGroup.map (g.inclExcluded h) z₀ p) := by
  obtain ⟨z₀, γ, d, -, hco, hd⟩ := hρ
  obtain ⟨d', -, hco', hd'⟩ := hρ'.exists_at_base z₀ γ
  exact ⟨z₀, γ, d, d', hco, hco', fun p => ⟨hd p, hd' p⟩⟩

/-- The representations a point determines are conjugate. -/
theorem Determines.exists_conj (hord : g.IsOrdered) (hc : c ∈ variety g n)
    (hρ : Determines g h x₀ c ρ) (hρ' : Determines g h x₀ c ρ') :
    ∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹ := by
  obtain ⟨z₀, γ, d, d', hco, hco', hd⟩ := exists_common_base hρ hρ'
  have := pathConnectedSpace_compl_idealVertices h z₀
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep z₀.1
  have : Nonempty τ := ⟨t⟩
  obtain ⟨a, ha, -⟩ := DecoratedRepresentation.equivalent_of_hasCoordinates hord
    (g.exists_nhds_loop_null_compl_idealVertices hord)
    (fun p q η => (Quotient.exists_rep η).imp fun b hb =>
      (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans hb) hc hco hco'
  refine ⟨a, fun p => ?_⟩
  obtain ⟨η, hη⟩ := g.exists_map_complementMap_excluded_eq h z₀ z₀
    (FundamentalGroup.toPath ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm p))
  have e : FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map (g.excludedMap h)
      z₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η))) = p :=
    (congrArg _ hη).trans ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).apply_symm_apply p)
  rw [← e, (hd _).1, (hd _).2]
  exact ha _

/-- **The signed sum of the elements depends only on the class of the representation**, for
signs that are opposite across the faces.

Route: every loop off the vertices is homotopic to one off the excluded points
(`TetrahedralGluing.exists_map_inclExcluded_eq`), so the two decorations have conjugate
representations, and `Ptolemy.DecoratedRepresentation.sum_simplexElement_eq_of_conj` applies. -/
theorem Determines.sum_simplexElement_eq {τ : Type v} [Fintype τ] {g : TetrahedralGluing τ}
    {h : g.space ≃ₜ BoundaryCollapse M} {c c' ℓ ℓ' : τ → Index n → ℂ} (hn : 2 ≤ n)
    (hord : g.IsOrdered) (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) (hc' : c' ∈ variety g n)
    (hℓ' : IsLogarithm g c' ℓ') (hρ : Determines g h x₀ c ρ) (hρ' : Determines g h x₀ c' ρ')
    (hconj : ∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹) :
    ∑ t, ε t • simplexElement g hc hℓ t = ∑ t, ε t • simplexElement g hc' hℓ' t := by
  obtain ⟨z₀, γ, d, d', hco, hco', hd⟩ := exists_common_base hρ hρ'
  have := pathConnectedSpace_compl_idealVertices h z₀
  obtain ⟨a, ha⟩ := hconj
  refine DecoratedRepresentation.sum_simplexElement_eq_of_conj hn hord ε hsign d d' ⟨a, fun p => ?_⟩
    hc hco hℓ hc' hco' hℓ'
  obtain ⟨η, hη⟩ := g.exists_map_inclExcluded_eq h hord z₀ z₀ (FundamentalGroup.toPath p)
  have e : FundamentalGroup.map (g.inclExcluded h) z₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)) = p := hη
  rw [← e, ← (hd _).1, ← (hd _).2, ha]

end Ptolemy

end
