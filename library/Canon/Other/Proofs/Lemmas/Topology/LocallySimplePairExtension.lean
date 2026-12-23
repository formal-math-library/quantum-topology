import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Homomorphisms on a union of two sets with tame intersection

Let two sets cover a space so that small neighbourhoods meet each of them in simply connected
sets and their intersection in path-connected sets, as for two manifolds glued along their common
boundary. Homomorphisms on the fundamental groups of the two sets that agree on that of the
intersection extend to the space: the existence part of the theorem of van Kampen for closed
pieces.

## Main results

* `Canon.exists_hom_of_locallySimple_pair`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- A homomorphism on loops and chosen paths from the base point give a transport of the paths. -/
theorem exists_transport_of_hom {Y : Type*} [TopologicalSpace Y] {o : Y} (p : ∀ a : Y, Path o a)
    (hp : p o = Path.refl o) (ψ : FundamentalGroup Y o →* H) :
    ∃ θ : ∀ ⦃a b : Y⦄, Quotient a b → H,
      (∀ {a b c : Y} (q : Quotient a b) (r : Quotient b c), θ (q.trans r) = θ q * θ r) ∧
      (∀ {a b : Y} (q : Quotient a b),
        θ q = (ψ (FundamentalGroup.fromPath (((mk (p a)).trans q).trans (mk (p b)).symm)))⁻¹) ∧
      ∀ z : FundamentalGroup Y o, θ z.toPath = (ψ z)⁻¹ := by
  refine ⟨fun a b q =>
    (ψ (FundamentalGroup.fromPath (((mk (p a)).trans q).trans (mk (p b)).symm)))⁻¹,
    fun {a b c} q r => ?_, fun q => rfl, fun z => ?_⟩
  · rw [← mul_inv_rev, ← map_mul]
    refine congrArg (fun t => (ψ t)⁻¹) ?_
    show ((mk (p a)).trans (q.trans r)).trans (mk (p c)).symm = (((mk (p a)).trans q).trans
      (mk (p b)).symm).trans (((mk (p b)).trans r).trans (mk (p c)).symm)
    simp only [trans_assoc]
    rw [← trans_assoc (mk (p b)).symm, symm_trans, refl_trans]
  · refine congrArg (fun t => (ψ t)⁻¹) ?_
    show ((mk (p o)).trans z.toPath).trans (mk (p o)).symm = z.toPath
    rw [hp, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
      refl_trans, trans_refl]

/-- Homomorphisms on two covering sets that agree on their intersection extend to the space, if
small neighbourhoods of each point meet each set that contains it in a simply connected set, miss
the others, and meet the intersection in a path-connected set. -/
theorem exists_hom_of_locallySimple_pair {U V : Set X} (hcov : U ∪ V = univ)
    (hU : IsPathConnected U) (hV : IsPathConnected V) (hUV : IsPathConnected (U ∩ V))
    (hloc : ∀ y : X, ∀ O ∈ 𝓝 y, ∃ N : Set X, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧
      (y ∈ U → SimplyConnectedSpace ↥(N ∩ U)) ∧ (y ∉ U → Disjoint N U) ∧
      (y ∈ V → SimplyConnectedSpace ↥(N ∩ V)) ∧ (y ∉ V → Disjoint N V) ∧
      (y ∈ U ∩ V → IsPathConnected (N ∩ (U ∩ V))))
    (x : ↥(U ∩ V)) (ψU : FundamentalGroup U (Set.inclusion inter_subset_left x) →* H)
    (ψV : FundamentalGroup V (Set.inclusion inter_subset_right x) →* H)
    (hψ : ∀ z : FundamentalGroup ↥(U ∩ V) x,
      ψU (FundamentalGroup.map
        ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ x z) =
      ψV (FundamentalGroup.map
        ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x z)) :
    ∃ ψ : FundamentalGroup X (x : X) →* H,
      (∀ z : FundamentalGroup U (Set.inclusion inter_subset_left x),
        ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) _ z) = ψU z) ∧
      ∀ z : FundamentalGroup V (Set.inclusion inter_subset_right x),
        ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) _ z) = ψV z := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 hU
  have := isPathConnected_iff_pathConnectedSpace.1 hV
  have := isPathConnected_iff_pathConnectedSpace.1 hUV
  let s : ∀ a : ↥(U ∩ V), Path x a := fun a =>
    if h : x = a then (Path.refl x).cast rfl h.symm else PathConnectedSpace.somePath x a
  have hs : s x = Path.refl x := by simp [s]
  let pU : ∀ a : U, Path (Set.inclusion inter_subset_left x) a := fun a =>
    if h : (a : X) ∈ V then
      ((s ⟨a, a.2, h⟩).map (continuous_inclusion inter_subset_left)).cast rfl rfl
    else PathConnectedSpace.somePath _ _
  let pV : ∀ a : V, Path (Set.inclusion inter_subset_right x) a := fun a =>
    if h : (a : X) ∈ U then
      ((s ⟨a, h, a.2⟩).map (continuous_inclusion inter_subset_right)).cast rfl rfl
    else PathConnectedSpace.somePath _ _
  have hpU : pU (Set.inclusion inter_subset_left x) = Path.refl _ := by
    simp only [pU, Set.coe_inclusion, dif_pos x.2.2]
    show ((s x).map (continuous_inclusion inter_subset_left)).cast rfl rfl = _
    rw [hs]
    rfl
  have hpV : pV (Set.inclusion inter_subset_right x) = Path.refl _ := by
    simp only [pV, Set.coe_inclusion, dif_pos x.2.1]
    show ((s x).map (continuous_inclusion inter_subset_right)).cast rfl rfl = _
    rw [hs]
    rfl
  obtain ⟨θU, hUtr, hUdef, hUz⟩ := exists_transport_of_hom pU hpU ψU
  obtain ⟨θV, hVtr, hVdef, hVz⟩ := exists_transport_of_hom pV hpV ψV
  -- the transports agree in the intersection
  have hmid : ∀ {a b : ↥(U ∩ V)} (γ : Path a b),
      θU (mk (γ.map (continuous_inclusion inter_subset_left))) =
        θV (mk (γ.map (continuous_inclusion inter_subset_right))) := by
    intro a b γ
    have h := hψ (FundamentalGroup.fromPath (mk (((s a).trans γ).trans (s b).symm)))
    rw [hUdef, hVdef]
    simp only [pU, pV, Set.coe_inclusion, dif_pos a.2.1, dif_pos a.2.2, dif_pos b.2.1,
      dif_pos b.2.2]
    refine congrArg Inv.inv (Eq.trans ?_ (h.trans ?_))
    · show _ = ψU (FundamentalGroup.fromPath (mk (Path.map _
        (continuous_inclusion inter_subset_left))))
      rw [Path.map_trans, Path.map_trans, mk_trans, mk_trans]
      rfl
    · show ψV (FundamentalGroup.fromPath (mk (Path.map _
        (continuous_inclusion inter_subset_right)))) = _
      rw [Path.map_trans, Path.map_trans, mk_trans, mk_trans]
      rfl
  -- gauges: functions that grow along small paths in either set by its transport
  let ι := {p : Set X × (X → H) // IsOpen p.1 ∧
    (∀ (a b : U) (γ : Path a b), (∀ t, (γ t : X) ∈ p.1) → p.2 b = p.2 a * θU (mk γ)) ∧
    ∀ (a b : V) (γ : Path a b), (∀ t, (γ t : X) ∈ p.1) → p.2 b = p.2 a * θV (mk γ)}
  have hgauge : ∀ y : X, ∃ i : ι, y ∈ i.1.1 := by
    intro y
    obtain ⟨N, hN, hyN, -, hNU, hNU', hNV, hNV', hNW⟩ := hloc y univ univ_mem
    have hyU : ∀ {a : X}, a ∈ N → a ∈ U → y ∈ U := fun {a} haN ha => by
      by_contra h
      exact (hNU' h).le_bot ⟨haN, ha⟩
    have hyV : ∀ {a : X}, a ∈ N → a ∈ V → y ∈ V := fun {a} haN ha => by
      by_contra h
      exact (hNV' h).le_bot ⟨haN, ha⟩
    let GU : ∀ a : X, a ∈ N ∩ U → H := fun a ha =>
      have := hNU (hyU ha.1 ha.2)
      θU (mk ((PathConnectedSpace.somePath
        (⟨y, hyN, hyU ha.1 ha.2⟩ : ↥(N ∩ U)) ⟨a, ha⟩).map
          (continuous_inclusion inter_subset_right)))
    let GV : ∀ a : X, a ∈ N ∩ V → H := fun a ha =>
      have := hNV (hyV ha.1 ha.2)
      θV (mk ((PathConnectedSpace.somePath
        (⟨y, hyN, hyV ha.1 ha.2⟩ : ↥(N ∩ V)) ⟨a, ha⟩).map
          (continuous_inclusion inter_subset_right)))
    -- on the intersection they agree
    have hGG : ∀ (a : X) (ha : a ∈ N ∩ U) (hb : a ∈ N ∩ V), GU a ha = GV a hb := by
      intro a ha hb
      have hyW : y ∈ U ∩ V := ⟨hyU ha.1 ha.2, hyV hb.1 hb.2⟩
      have := hNU hyW.1
      have := hNV hyW.2
      have := isPathConnected_iff_pathConnectedSpace.1 (hNW hyW)
      let w := PathConnectedSpace.somePath (⟨y, hyN, hyW⟩ : ↥(N ∩ (U ∩ V)))
        ⟨a, ha.1, ha.2, hb.2⟩
      have h1 : N ∩ (U ∩ V) ⊆ N ∩ U := inter_subset_inter_right _ inter_subset_left
      have h2 : N ∩ (U ∩ V) ⊆ N ∩ V := inter_subset_inter_right _ inter_subset_right
      calc GU a ha
          = θU (mk ((w.map (continuous_inclusion h1)).map
              (continuous_inclusion inter_subset_right))) :=
            congrArg (θU (a := ⟨y, hyW.1⟩) (b := ⟨a, ha.2⟩)) (Path.Homotopic.Quotient.eq.2
              ((SimplyConnectedSpace.paths_homotopic _ _).map
                ⟨Set.inclusion (inter_subset_right (s := N) (t := U)), continuous_inclusion _⟩))
        _ = θV (mk ((w.map (continuous_inclusion h2)).map
              (continuous_inclusion inter_subset_right))) :=
            hmid (w.map (continuous_inclusion (inter_subset_right (s := N) (t := U ∩ V))))
        _ = GV a hb :=
            congrArg (θV (a := ⟨y, hyW.2⟩) (b := ⟨a, hb.2⟩)) (Path.Homotopic.Quotient.eq.2
              ((SimplyConnectedSpace.paths_homotopic _ _).map
                ⟨Set.inclusion (inter_subset_right (s := N) (t := V)), continuous_inclusion _⟩))
    let G : X → H := fun a =>
      if ha : a ∈ N ∩ U then GU a ha else if hb : a ∈ N ∩ V then GV a hb else 1
    have hGV : ∀ (a : X) (hb : a ∈ N ∩ V), G a = GV a hb := fun a hb => by
      by_cases ha : a ∈ N ∩ U <;> simp only [G, ha, hb, dite_true, dite_false]
      exact hGG a ha hb
    refine ⟨⟨(N, G), hN, fun a b γ hγ => ?_, fun a b γ hγ => ?_⟩, hyN⟩
    · have ha : (a : X) ∈ N ∩ U := ⟨γ.source ▸ hγ 0, a.2⟩
      have hb : (b : X) ∈ N ∩ U := ⟨γ.target ▸ hγ 1, b.2⟩
      have := hNU (hyU ha.1 ha.2)
      let γ' : Path (⟨a, ha⟩ : ↥(N ∩ U)) ⟨b, hb⟩ :=
        pathInSet ((γ.map continuous_subtype_val).cast rfl rfl) fun t => ⟨hγ t, (γ t).2⟩
      simp only [G, dif_pos ha, dif_pos hb, GU]
      refine (congrArg (θU (a := ⟨y, _⟩) (b := b)) (Path.Homotopic.Quotient.eq.2
        ((SimplyConnectedSpace.paths_homotopic _
          ((PathConnectedSpace.somePath (⟨y, hyN, hyU ha.1 ha.2⟩ : ↥(N ∩ U)) ⟨a, ha⟩).trans
            γ')).map ⟨Set.inclusion (inter_subset_right (s := N) (t := U)),
              continuous_inclusion _⟩))).trans ?_
      rw [Path.map_trans, mk_trans]
      exact hUtr _ (mk γ)
    · have ha : (a : X) ∈ N ∩ V := ⟨γ.source ▸ hγ 0, a.2⟩
      have hb : (b : X) ∈ N ∩ V := ⟨γ.target ▸ hγ 1, b.2⟩
      have := hNV (hyV ha.1 ha.2)
      let γ' : Path (⟨a, ha⟩ : ↥(N ∩ V)) ⟨b, hb⟩ :=
        pathInSet ((γ.map continuous_subtype_val).cast rfl rfl) fun t => ⟨hγ t, (γ t).2⟩
      simp only [hGV _ ha, hGV _ hb, GV]
      refine (congrArg (θV (a := ⟨y, _⟩) (b := b)) (Path.Homotopic.Quotient.eq.2
        ((SimplyConnectedSpace.paths_homotopic _
          ((PathConnectedSpace.somePath (⟨y, hyN, hyV ha.1 ha.2⟩ : ↥(N ∩ V)) ⟨a, ha⟩).trans
            γ')).map ⟨Set.inclusion (inter_subset_right (s := N) (t := V)),
              continuous_inclusion _⟩))).trans ?_
      rw [Path.map_trans, mk_trans]
      exact hVtr _ (mk γ)
  let L : LocalGauges X H ι :=
    { baseSet := fun i => i.1.1
      isOpen_baseSet := fun i => i.2.1
      exists_mem := hgauge
      gauge := fun i => i.1.2
      eventually_eq := fun i j y hy => by
        obtain ⟨N, hN, hyN, hsub, hNU, hNU', hNV, hNV', -⟩ :=
          hloc y _ ((i.2.1.inter j.2.1).mem_nhds hy)
        filter_upwards [hN.mem_nhds hyN] with a ha
        rcases hcov.ge (mem_univ a) with h | h
        · have hy' : y ∈ U := by
            by_contra hn
            exact (hNU' hn).le_bot ⟨ha, h⟩
          have := hNU hy'
          let w₀ := PathConnectedSpace.somePath (⟨y, hyN, hy'⟩ : ↥(N ∩ U)) ⟨a, ha, h⟩
          let w := w₀.map (continuous_inclusion inter_subset_right)
          have hw : ∀ t, (w t : X) ∈ N := fun t => (w₀ t).2.1
          rw [i.2.2.1 ⟨y, hy'⟩ ⟨a, h⟩ w fun t => (hsub (hw t)).1,
            j.2.2.1 ⟨y, hy'⟩ ⟨a, h⟩ w fun t => (hsub (hw t)).2, mul_inv_rev, mul_assoc,
            mul_inv_cancel_left]
        · have hy' : y ∈ V := by
            by_contra hn
            exact (hNV' hn).le_bot ⟨ha, h⟩
          have := hNV hy'
          let w₀ := PathConnectedSpace.somePath (⟨y, hyN, hy'⟩ : ↥(N ∩ V)) ⟨a, ha, h⟩
          let w := w₀.map (continuous_inclusion inter_subset_right)
          have hw : ∀ t, (w t : X) ∈ N := fun t => (w₀ t).2.1
          rw [i.2.2.2 ⟨y, hy'⟩ ⟨a, h⟩ w fun t => (hsub (hw t)).1,
            j.2.2.2 ⟨y, hy'⟩ ⟨a, h⟩ w fun t => (hsub (hw t)).2, mul_inv_rev, mul_assoc,
            mul_inv_cancel_left] }
  -- a path in one of the sets has as holonomy its transport
  have hext : ∀ {W : Set X} (θ : ∀ ⦃a b : W⦄, Quotient a b → H),
      (∀ {a b c : W} (q : Quotient a b) (r : Quotient b c), θ (q.trans r) = θ q * θ r) →
      (∀ (i : ι) (a b : W) (γ : Path a b), (∀ t, (γ t : X) ∈ i.1.1) →
        i.1.2 b = i.1.2 a * θ (mk γ)) →
      ∀ (a b : W) (γ : Path a b), L.holonomy (mk (γ.map continuous_subtype_val)) = θ (mk γ) := by
    intro W θ htr hg a b γ
    let φ : I → H := fun t => θ (mk (γ.subpath 0 t))
    have hφ : L.IsParallel (γ.map continuous_subtype_val) φ := by
      intro t₀
      obtain ⟨i, hi⟩ := hgauge (γ t₀ : X)
      refine ⟨i, hi, ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
        ((i.2.1.preimage (continuous_subtype_val.comp γ.continuous)).mem_nhds hi)
      filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht
      have hin : ∀ u, (γ.subpath t₀ t u : X) ∈ i.1.1 := fun u => by
        obtain ⟨v, hv, e⟩ : γ.subpath t₀ t u ∈ γ '' uIcc t₀ t :=
          γ.range_subpath t₀ t ▸ mem_range_self u
        rw [← e]
        refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 ht)))
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        exact abs_sub_left_of_mem_uIcc (show (v : ℝ) ∈ uIcc (t₀ : ℝ) t by
          rcases le_total t₀ t with hst | hst
          · rw [uIcc_of_le hst] at hv
            rw [uIcc_of_le (show (t₀ : ℝ) ≤ t from hst)]
            exact hv
          · rw [uIcc_of_ge hst] at hv
            rw [uIcc_of_ge (show (t : ℝ) ≤ t₀ from hst)]
            exact hv)
      have e' : φ t = φ t₀ * θ (mk (γ.subpath t₀ t)) := by
        rw [← htr, ← mk_trans]
        exact congrArg (θ (a := γ 0) (b := γ t))
          (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 t₀ t⟩).symm
      show φ t * (i.1.2 (γ t : X))⁻¹ = φ t₀ * (i.1.2 (γ t₀ : X))⁻¹
      rw [e', hg i _ _ _ hin, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    have h0 : φ 0 = 1 := by
      have := htr (Quotient.refl (γ 0)) (Quotient.refl (γ 0))
      rw [refl_trans, left_eq_mul] at this
      simpa [φ] using this
    have h1 := L.eq_mul_holonomy hφ
    rw [h0, one_mul] at h1
    refine h1.symm.trans ?_
    have hsame : ∀ {a' b' : W} (δ : Path a' b'), (∀ t, δ t = γ t) → θ (mk δ) = θ (mk γ) := by
      intro a' b' δ h
      obtain rfl : a' = a := by simpa using h 0
      obtain rfl : b' = b := by simpa using h 1
      rw [Path.ext (funext h)]
    exact hsame (γ.subpath 0 1) fun t => by simp
  refine ⟨MonoidHom.mk' (fun z => (L.holonomy z.toPath)⁻¹) fun z w => ?_, fun z => ?_, fun z => ?_⟩
  · rw [← mul_inv_rev]
    exact congrArg Inv.inv (L.holonomy_trans _ _)
  · induction z using Path.Homotopic.Quotient.ind with | mk p =>
    show (L.holonomy (mk (p.map continuous_subtype_val)))⁻¹ = _
    rw [hext θU hUtr (fun i => i.2.2.1) _ _ p, show θU (mk p) = _ from hUz (mk p), inv_inv]
  · induction z using Path.Homotopic.Quotient.ind with | mk p =>
    show (L.holonomy (mk (p.map continuous_subtype_val)))⁻¹ = _
    rw [hext θV hVtr (fun i => i.2.2.2) _ _ p, show θV (mk p) = _ from hVz (mk p), inv_inv]

end Canon

end
