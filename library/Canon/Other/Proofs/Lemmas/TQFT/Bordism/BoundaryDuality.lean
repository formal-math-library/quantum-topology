import Canon.Other.Proofs.Lemmas.Manifold.LagrangianSum
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapPairing

/-!
# Duality at the boundary of a bordism of surfaces

If capping with a relative fundamental chain is acyclic on the whole bordism, a pair of classes of
the two ends that is orthogonal to every extendable pair extends itself: its obstruction in
supported second cohomology caps to a class on which every one-cocycle vanishes, so it vanishes.
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon.Bordism

open scoped _root_.Manifold
open FiniteGauge EdgeTwist

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y)

lemma collars_mem_interior {p : (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1}
    (hp : 0 < Manifold.halfLineCoord p.2) :
    W.collars p ∈ (collarModel 2).interior W.carrier :=
  W.isInteriorPoint_of_mem_away hp fun ⟨q, hq, he⟩ ↦ by
    rw [W.isOpenEmbedding_collars.injective he] at hq
    exact lt_irrefl _ (show Manifold.halfLineCoord p.2 < Manifold.halfLineCoord p.2 from hq)

lemma mem_range_collars_of_notMem_interior {w : W.carrier}
    (hw : w ∉ (collarModel 2).interior W.carrier) : w ∈ range W.collars := by
  have hb : w ∈ (collarModel 2).boundary W.carrier := by
    rw [← ModelWithCorners.compl_interior]; exact hw
  rw [W.boundary_eq] at hb
  rcases hb with ⟨⟨x, t⟩, -, rfl⟩ | ⟨⟨y, t⟩, -, rfl⟩
  exacts [⟨(Sum.inl x, t), rfl⟩, ⟨(Sum.inr y, t), rfl⟩]

/-- Pushing moves every point into the interior, along a path in the interior if it is there. -/
lemma pushAlong_mem_interior {s : unitInterval} {w : W.carrier}
    (h : (0 : ℝ) < s ∨ w ∈ (collarModel 2).interior W.carrier) :
    W.pushAlong s w ∈ (collarModel 2).interior W.carrier := by
  by_cases hw : w ∈ range W.collars
  · obtain ⟨p, rfl⟩ := hw
    rw [W.pushAlong_collars]
    refine W.collars_mem_interior (?_ : 0 < Manifold.halfLineCoord (Manifold.halfLineMk _))
    have h0 := Manifold.halfLineCoord_nonneg p.2
    have hpos : 0 < pushHeight s (Manifold.halfLineCoord p.2) := by
      rcases h with h | h
      · exact lt_max_of_lt_right (mul_pos h (by linarith))
      · refine lt_max_of_lt_left (h0.lt_of_ne fun he ↦ ?_)
        have hb : W.collars p ∈ (collarModel 2).boundary W.carrier := by
          rw [W.boundary_eq]
          obtain ⟨z | z, t⟩ := p <;> obtain rfl := Manifold.halfLineCoord_eq_zero.1 he.symm
          · exact Or.inl ⟨(z, 0), rfl, rfl⟩
          · exact Or.inr ⟨(z, 0), rfl, rfl⟩
        rw [← ModelWithCorners.compl_interior] at hb
        exact hb h
    simpa [hpos.le] using hpos
  · rw [W.pushAlong_eq_self s fun ⟨p, _, e⟩ ↦ hw ⟨p, e⟩]
    by_contra hn
    exact hw (W.mem_range_collars_of_notMem_interior hn)

/-- A cochain of the two ends spread over their collars, zero on the other simplices. -/
def collarCochain (a : SingularSimplex (X.carrier ⊕ Y.carrier) 1 → ℝ) :
    SingularSimplex W.carrier 1 → ℝ :=
  Function.extend (fun ρ ↦ W.collars.comp ρ)
    (fun ρ ↦ a ((⟨Prod.fst, continuous_fst⟩ : C(_, X.carrier ⊕ Y.carrier)).comp ρ)) 0

lemma collarCochain_comp (a : SingularSimplex (X.carrier ⊕ Y.carrier) 1 → ℝ)
    (ρ : SingularSimplex ((X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) 1) :
    W.collarCochain a (W.collars.comp ρ) =
      a ((⟨Prod.fst, continuous_fst⟩ : C(_, X.carrier ⊕ Y.carrier)).comp ρ) :=
  Function.Injective.extend_apply (fun _ _ h ↦ ContinuousMap.ext fun t ↦
    W.isOpenEmbedding_collars.injective (DFunLike.congr_fun h t)) _ _ _

lemma coboundary_collarCochain {a : SingularSimplex (X.carrier ⊕ Y.carrier) 1 → ℝ}
    (ha : IsRealOneCocycle a) {τ : SingularSimplex W.carrier 2}
    (hτ : range τ ⊆ range W.collars) :
    (EdgeTwist.trivial W.carrier ℝ).coboundary 1 (W.collarCochain a) τ = 0 := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, W.collars.comp ρ = τ := by
    let e := W.isOpenEmbedding_collars.isEmbedding.toHomeomorph
    refine ⟨(⟨e.symm, e.symm.continuous⟩ : C(range W.collars, _)).comp
      ⟨fun t ↦ ⟨τ t, hτ ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩, ContinuousMap.ext fun t ↦ ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨τ t, hτ ⟨t, rfl⟩⟩)
  rw [← coboundary_trivial_comp W.collars (W.collarCochain a) ρ]
  simp only [collarCochain_comp]
  rw [coboundary_trivial_comp _ a]
  exact congrFun (coboundary_trivial_eq_zero_iff.2 ha) _

/-- A pair of classes of the ends that is orthogonal to the extendable pairs extends, if capping
with a relative fundamental chain is acyclic. -/
theorem mem_boundaryRelation_of_isAcyclicOn {zX : singularChains X.carrier 2}
    (hX : IsFundamentalCycle X.orientation zX) {zY : singularChains Y.carrier 2}
    (hY : IsFundamentalCycle Y.orientation zY) {c : singularChains W.carrier 3}
    (hc : singularBoundary W.carrier 2 c =
      pushChain (outInclusion W) 2 zY - pushChain (inInclusion W) 2 zX)
    (hI : IsOpen ((collarModel 2).interior W.carrier))
    (hμ : (EdgeTwist.trivial W.carrier ℝ).boundary 2 (scalarChain ℝ 3 c) ∈
      twistedWithin ℝ ((collarModel 2).boundary W.carrier) 2)
    (hac : ((EdgeTwist.trivial ((collarModel 2).interior W.carrier) ℝ).capTheory
      (scalarChain ℝ 3 c) hI hμ).IsAcyclicOn univ)
    {p : RealFirstCohomology X.carrier × RealFirstCohomology Y.carrier}
    (hp : p ∈ (relationForm X.cupForm Y.cupForm).orthogonal W.boundaryRelation) :
    p ∈ W.boundaryRelation := by
  classical
  set I := (collarModel 2).interior W.carrier with hIdef
  set B := (collarModel 2).boundary W.carrier with hBdef
  set μ := scalarChain ℝ 3 c
  have hBI : Iᶜ = B := ModelWithCorners.compl_interior
  obtain ⟨y, hyX, hyY⟩ := exists_map_inlMap_eq_map_inrMap_eq p.1 p.2
  obtain ⟨a, ha⟩ := exists_cochain_eq_cycleClass y
  have hac' : IsRealOneCocycle a := isRealOneCocycle_of_cycleClass ha
  set A := W.collarCochain a
  let ι : C(I, W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ : SingularSimplex I 2 → ℝ :=
    (EdgeTwist.trivial I ℝ).coboundary 1 fun σ ↦ A (ι.comp σ)
  have hφ : φ ∈ (EdgeTwist.trivial I ℝ).supportedCocycles 2 := by
    refine ⟨fun x hx ↦ ⟨range W.collars, W.isOpenEmbedding_collars.isOpen_range.mem_nhds
      (W.mem_range_collars_of_notMem_interior hx), fun σ hσ ↦ ?_⟩, ?_⟩
    · exact (coboundary_trivial_comp ι A σ).trans (W.coboundary_collarCochain hac' hσ)
    · show (EdgeTwist.trivial I ℝ).inv.coboundary 2 φ = 0
      rw [EdgeTwist.trivial_inv]
      exact EdgeTwist.coboundary_coboundary _ _
  have hzero : (EdgeTwist.trivial I ℝ).capCocycle hI hμ (show 2 + 1 = 2 + 1 from rfl)
      ⟨φ, hφ⟩ = 0 := by
    refine ((EdgeTwist.trivial I ℝ).capCocycle_spec hI hμ rfl ⟨φ, hφ⟩).unique _ ?_
    have hcover : ∀ x, x ∈ I ∨ x ∈ range W.collars := fun x ↦
      (em (x ∈ I)).imp_right W.mem_range_collars_of_notMem_interior
    filter_upwards [(EdgeTwist.trivial I ℝ).capCocycle_spec hI hμ rfl ⟨φ, hφ⟩,
      eventually_linearCombination_cap_coboundary (A := A) hI
        W.isOpenEmbedding_collars.isOpen_range hcover (fun x hx ↦
          W.mem_range_collars_of_notMem_interior (hBI.ge hx)) hμ
        fun τ hτ ↦ W.coboundary_collarCochain hac' hτ]
      with r ⟨hr, _⟩ hval
    refine ⟨hr, relClass_eq_zero.2 ?_⟩
    set z := (EdgeTwist.trivial I ℝ).cap (show 2 + 1 = 2 + 1 from rfl) φ
      (restrictChain ℝ I 3 (subdivisions μ r))
    have hz0 : (EdgeTwist.trivial I ℝ).boundary 0 z = 0 := by
      have h : (EdgeTwist.trivial I ℝ).boundary 0 z ∈
          twistedWithin ℝ (Subtype.val ⁻¹' B) 0 := hr.2
      rw [show Subtype.val ⁻¹' B = (∅ : Set I) from
        eq_empty_of_forall_notMem fun x hx ↦ (hBI.ge hx) x.2] at h
      exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ ↦
        (range_nonempty σ).ne_empty (subset_empty_iff.1 (h hσ)))
    suffices ∀ b, IsRealOneCocycle b → linearCombination ℝ b z = 0 by
      obtain ⟨w, hw⟩ := exists_boundary_eq_of_forall_cocycle this
      exact ⟨w, by rw [twistedWithin_univ]; trivial,
        by rw [show (EdgeTwist.trivial I ℝ).boundary 1 w = z from hw, sub_self]; exact zero_mem _⟩
    intro b hb
    let s : C(W.carrier, I) := ⟨fun w ↦ ⟨W.push w, W.pushAlong_mem_interior (s := 1)
      (Or.inl one_pos)⟩, W.push.continuous.subtype_mk _⟩
    let b' : SingularSimplex W.carrier 1 → ℝ := fun σ ↦ b (s.comp σ)
    have hb' : IsRealOneCocycle b' := fun σ ↦ hb (s.comp σ)
    obtain ⟨v, hv⟩ := exists_isRepresentedBy_of_isRealOneCocycle hb'
    -- the two cocycles differ by a coboundary, as pushing is homotopic to the identity inside
    obtain ⟨g, hg⟩ : ∃ g : SingularSimplex I 0 → ℝ,
        (EdgeTwist.trivial I ℝ).coboundary 0 g = fun σ ↦ b' (ι.comp σ) - b σ := by
      obtain ⟨u, hu⟩ := exists_isRepresentedBy_of_isRealOneCocycle hb
      have hhom : (s.comp ι).Homotopic (ContinuousMap.id I) := by
        refine ⟨{ toFun := fun q ↦ ⟨W.pushAlong (unitInterval.symm q.1) q.2.1,
                    W.pushAlong_mem_interior (Or.inr q.2.2)⟩
                  continuous_toFun := (W.continuous_pushAlong.comp
                    ((unitInterval.continuous_symm.comp continuous_fst).prodMk
                      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
                  map_zero_left := fun q ↦ Subtype.ext ?_
                  map_one_left := fun q ↦ Subtype.ext ?_ }⟩
        · simp [s, ι, Bordism.push]
        · show W.pushAlong (unitInterval.symm 1) q.1 = q.1
          rw [unitInterval.symm_one]
          by_cases h : q.1 ∈ range W.collars
          · obtain ⟨p, hp⟩ := h
            simp [← hp, W.pushAlong_collars, pushHeight, Manifold.halfLineCoord_nonneg p.2]
          · exact W.pushAlong_eq_self 0 fun ⟨p, _, e⟩ ↦ h ⟨p, e⟩
      obtain ⟨g, hg⟩ := exists_eq_sub_vertex (a := fun σ ↦ b' (ι.comp σ) - b σ) fun z hz ↦ by
        have e₁ := (hu.map (s.comp ι)) ⟨z, hz⟩
        rw [show RealFirstCohomology.map (s.comp ι) u = u from AddMonoidHom.ext fun x ↦
          (congrArg u
            (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hhom x)).trans
          (congrArg u (singularHomologyMap_id x)), ← hu ⟨z, hz⟩] at e₁
        rw [show evalChain (fun σ ↦ b' (ι.comp σ) - b σ) =
          evalChain (fun σ ↦ b ((s.comp ι).comp σ)) - evalChain b from
            singularChains_addHom_ext fun σ ↦ by simp [b', ContinuousMap.comp_assoc],
          AddMonoidHom.sub_apply, e₁, sub_self]
      refine ⟨g, funext fun σ ↦ ?_⟩
      have hface : ∀ k : Fin 2, σ.face k = σ.vertex (k.succAbove 0) := fun k ↦
        ContinuousMap.ext fun p ↦ congrArg σ (congrArg (fun f ↦ stdSimplex.map f p)
          (funext fun x ↦ congrArg _ (Subsingleton.elim (α := Fin 1) x 0)))
      rw [hg σ]
      simp [EdgeTwist.coboundary_apply, Fin.sum_univ_two, EdgeTwist.height, EdgeTwist.segment,
        EdgeTwist.trivial, sub_eq_add_neg, hface]
    have hbz : linearCombination ℝ b z = linearCombination ℝ (fun σ ↦ b' (ι.comp σ)) z := by
      have e : linearCombination ℝ (fun σ ↦ b' (ι.comp σ)) =
          linearCombination ℝ b + linearCombination ℝ ((EdgeTwist.trivial I ℝ).coboundary 0 g) :=
        lhom_ext fun σ t ↦ by simp [hg, mul_sub]
      rw [e, LinearMap.add_apply, ← linearCombination_boundary, hz0, map_zero, add_zero]
    calc linearCombination ℝ b z = linearCombination ℝ (fun σ ↦ b' (ι.comp σ)) z := hbz
      _ = linearCombination ℝ (realCupCochain A b')
            (scalarChain ℝ 2 (singularBoundary W.carrier 2 c)) := by
        rw [hval b' hb', ← boundary_scalarChain]
      _ = 0 := by
        rw [linearCombination_scalarChain, hc, map_sub]
        have hpull : ∀ {S : Type} [TopologicalSpace S] (f : C(S, W.carrier))
            (d : singularChains S 2), evalChain (realCupCochain A b') (pushChain f 2 d) =
              evalChain (realCupCochain (fun σ ↦ A (f.comp σ)) fun σ ↦ b' (f.comp σ)) d :=
          fun f d ↦ DFunLike.congr_fun (singularChains_addHom_ext
            (f := (evalChain (realCupCochain A b')).comp (pushChain f 2)) fun σ ↦ by
              simp only [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
              rfl) d
        have hin : ∀ σ, A ((inInclusion W).comp σ) = a (inlMap.comp σ) := fun σ ↦
          (W.collarCochain_comp a
            ((⟨fun x ↦ (Sum.inl x, 0), by fun_prop⟩ : C(X.carrier, _)).comp σ))
        have hout : ∀ σ, A ((outInclusion W).comp σ) = a (inrMap.comp σ) := fun σ ↦
          (W.collarCochain_comp a
            ((⟨fun x ↦ (Sum.inr x, 0), by fun_prop⟩ : C(Y.carrier, _)).comp σ))
        have h : relationForm X.cupForm Y.cupForm (RealFirstCohomology.map (inInclusion W) v,
            RealFirstCohomology.map (outInclusion W) v) p = 0 :=
          hp (W.boundaryRestriction v) ⟨v, rfl⟩
        rw [relationForm_apply, ← LinearMap.IsAlt.neg X.cupForm_isAlt p.1,
          ← LinearMap.IsAlt.neg Y.cupForm_isAlt p.2] at h
        rw [hpull, hpull, funext hin, funext hout,
          ← X.cupForm_eq_evalChain hX
            (RealFirstCohomology.IsRepresentedBy.map ha inlMap) (hv.map (inInclusion W)),
          ← Y.cupForm_eq_evalChain hY
            (RealFirstCohomology.IsRepresentedBy.map ha inrMap) (hv.map (outInclusion W)),
          hyX, hyY]
        linarith
  have hmem : φ ∈ (EdgeTwist.trivial I ℝ).supportedCoboundaries 2 := by
    have hinj := ((EdgeTwist.trivial I ℝ).capHomology_bijective hI hμ hac
      (show 2 + 1 = 2 + 1 from rfl)).1
    have h0 : Submodule.Quotient.mk (⟨φ, hφ⟩ : (EdgeTwist.trivial I ℝ).supportedCocycles 2) =
        (0 : (EdgeTwist.trivial I ℝ).SupportedCohomology 2) :=
      hinj (hzero.trans (map_zero _).symm)
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact h1
  obtain ⟨ξ, hξ, hξd⟩ := hmem
  rw [EdgeTwist.trivial_inv] at hξd
  choose U hU hU' using fun x : B ↦ hξ x.1 (hBI.ge x.2)
  let V : Option B → Set W.carrier := fun o ↦ o.elim I fun x ↦ interior (U x) ∩ range W.collars
  let e : SingularSimplex W.carrier 1 → ℝ := fun σ ↦
    if h : range σ ⊆ I then A σ - ξ ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    else A σ
  have he : ∀ x, ∀ σ : SingularSimplex W.carrier 1, range σ ⊆ V (some x) → e σ = A σ :=
    fun x σ hσ ↦ by
    by_cases h : range σ ⊆ I
    · simp only [e, dif_pos h]
      rw [hU' x, sub_zero]
      rintro _ ⟨t, rfl⟩
      exact interior_subset (hσ ⟨t, rfl⟩).1
    · simp only [e, dif_neg h]
  have heI : ∀ σ : SingularSimplex I 1, e (ι.comp σ) = A (ι.comp σ) - ξ σ := fun σ ↦ by
    have h : range (ι.comp σ) ⊆ I := range_subset_iff.2 fun t ↦ (σ t).2
    simp only [e, dif_pos h]
    rfl
  have hVo : ∀ o, IsOpen (V o) := by
    rintro (_ | _)
    exacts [hI, isOpen_interior.inter W.isOpenEmbedding_collars.isOpen_range]
  have hVc : ∀ x, ∃ o, x ∈ V o := fun x ↦ (em (x ∈ I)).elim (fun h ↦ ⟨none, h⟩) fun h ↦
    ⟨some ⟨x, hBI.le h⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hBI.le h⟩),
      W.mem_range_collars_of_notMem_interior h⟩
  obtain ⟨u₀, hu₀, hu₀e⟩ := (EdgeTwist.trivial W.carrier ℝ).exists_cocycle_eq_on_small
    (φ := e) hVo hVc fun σ ↦ by
      rintro ⟨_ | x, hσ⟩
      · obtain ⟨τ, rfl⟩ : ∃ τ : SingularSimplex I 2, ι.comp τ = σ :=
          ⟨⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
        rw [← coboundary_trivial_comp ι e τ, funext heI,
          show (fun σ : SingularSimplex I 1 ↦ A (ι.comp σ) - ξ σ) =
            (fun σ : SingularSimplex I 1 ↦ A (ι.comp σ)) - ξ from rfl, map_sub, hξd]
        exact sub_self _
      · rw [show (EdgeTwist.trivial W.carrier ℝ).coboundary 1 e σ =
            (EdgeTwist.trivial W.carrier ℝ).coboundary 1 A σ by
          simp only [EdgeTwist.coboundary_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [he x (σ.face i) ((range_comp_subset_range _ σ).trans hσ)]]
        exact W.coboundary_collarCochain hac' (hσ.trans inter_subset_right)
  obtain ⟨u, hu⟩ := exists_isRepresentedBy_of_isRealOneCocycle
    (coboundary_trivial_eq_zero_iff.1 hu₀)
  have key : ∀ {S : Type} [TopologicalSpace S] (i : C(S, W.carrier))
      (j : C(S, X.carrier ⊕ Y.carrier)), (∀ s, i s ∈ B) →
      (∀ σ : SingularSimplex S 1, A (i.comp σ) = a (j.comp σ)) →
      RealFirstCohomology.map i u = RealFirstCohomology.map j y := by
    intro S _ i j hi hij
    let d : SingularSimplex S 1 → ℝ := fun σ ↦ u₀ (i.comp σ) - a (j.comp σ)
    have hd : (EdgeTwist.trivial S ℝ).coboundary 1 d = 0 := funext fun σ ↦ by
      rw [show d = (fun σ ↦ u₀ (i.comp σ)) - fun σ ↦ a (j.comp σ) from rfl, map_sub,
        Pi.sub_apply, coboundary_trivial_comp i u₀, coboundary_trivial_comp j a, hu₀,
        coboundary_trivial_eq_zero_iff.2 hac']
      simp
    obtain ⟨ψ, -, hψ⟩ := (EdgeTwist.trivial S ℝ).exists_small_coboundary_eq
      (U := fun x : B ↦ i ⁻¹' V (some x)) (fun x ↦ (hVo _).preimage i.continuous)
      (fun s ↦ by
        obtain ⟨_ | x, hx⟩ := hVc (i s)
        · exact absurd hx (hBI.ge (hi s))
        · exact ⟨x, hx⟩) hd fun σ ⟨x, hx⟩ ↦ by
        have hr : range (i.comp σ) ⊆ V (some x) := by
          rintro _ ⟨t, rfl⟩
          exact hx ⟨t, rfl⟩
        rw [show d σ = u₀ (i.comp σ) - a (j.comp σ) from rfl, hu₀e _ ⟨_, hr⟩, he x _ hr, hij,
          sub_self]
    refine AddMonoidHom.ext fun h ↦ ?_
    obtain ⟨z, rfl⟩ := cycleClass_surjective h
    rw [← (hu.map i) z, ← (RealFirstCohomology.IsRepresentedBy.map ha j) z, ← sub_eq_zero,
      ← linearCombination_scalarChain (R := ℝ), ← linearCombination_scalarChain (R := ℝ)]
    have e' : linearCombination ℝ (fun σ ↦ u₀ (i.comp σ)) -
        linearCombination ℝ (fun σ ↦ a (j.comp σ)) =
          linearCombination ℝ ((EdgeTwist.trivial S ℝ).coboundary 0 ψ) :=
      lhom_ext fun σ t ↦ by simp [hψ, d, mul_sub]
    rw [← LinearMap.sub_apply, e', ← linearCombination_boundary, boundary_scalarChain,
      show singularBoundary S 0 z.1 = 0 from z.2, map_zero, map_zero]
  refine mem_boundaryRelation.2 ⟨u, ?_, ?_⟩
  · rw [← hyX]
    refine key (inInclusion W) inlMap (fun x ↦ ?_) fun σ ↦ ?_
    · rw [hBdef, W.boundary_eq]; exact Or.inl ⟨(x, 0), rfl, rfl⟩
    · exact W.collarCochain_comp a
        ((⟨fun x ↦ (Sum.inl x, 0), by fun_prop⟩ : C(X.carrier, _)).comp σ)
  · rw [← hyY]
    refine key (outInclusion W) inrMap (fun x ↦ ?_) fun σ ↦ ?_
    · rw [hBdef, W.boundary_eq]; exact Or.inr ⟨(x, 0), rfl, rfl⟩
    · exact W.collarCochain_comp a
        ((⟨fun x ↦ (Sum.inr x, 0), by fun_prop⟩ : C(Y.carrier, _)).comp σ)

end Canon.Bordism

end
