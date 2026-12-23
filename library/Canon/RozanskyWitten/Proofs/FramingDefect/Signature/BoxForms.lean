/-
Cocycles with compact support in an openly embedded handlebody without dots.
-/
import Canon.Bridge.Proofs.Kirby.OpenHandlebody.Signature

/-!
# Cocycles with compact support in a handlebody

In an openly embedded handlebody of a framed link a real cocycle with compact support has numbers
at the components, every choice of numbers occurs, and the cup form of two such cocycles is the
linking form of their numbers.  Cocycles with supports in disjoint sets have cup form zero.
These are the steps of the computation of the signature of a handlebody, for links without dots.

## Main results

* `ConjectureProofs.FramingDefect.exists_boxForm_of_vanishing`, `exists_cocycle_boxForm`
* `ConjectureProofs.FramingDefect.cupEvaluation_eq_dotProduct`
* `ConjectureProofs.FramingDefect.cupEvaluation_eq_zero_of_disjoint`
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix Real
open Set Metric Function Matrix Filter

namespace ConjectureProofs.FramingDefect

open Canon Canon.Link Canon.BoxCochain Canon.IntegralForm

variable {M : Type} [TopologicalSpace M] [T2Space M] {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : EuclideanSpace ℝ (Fin 4) → M}
  {σ : {i // i ∉ (∅ : Finset (Fin F.numComponents))} → ℂ × ℂ → M}

/-- The interior of the handlebody in the manifold. -/
def handlebody (F : SpatialFramedLink) (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin 4) → M)
    (σ : {i // i ∉ (∅ : Finset (Fin F.numComponents))} → ℂ × ℂ → M) : Set M :=
  ψ '' F.toLink.dottedBall ∅ Δ ∪ ⋃ i, range (σ i)

/-- A cocycle with compact support in the handlebody has numbers at the components. -/
theorem exists_boxForm_of_vanishing (h : F.IsOpenHandlebodyEmbedding ∅ τ Δ ψ σ) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ handlebody F Δ ψ σ) {y : Canon.SingularSimplex M 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles (∅ : Set M))
    (hyK : ∀ s : Canon.SingularSimplex M 2, range s ⊆ Kᶜ → y s = 0) :
    ∃ d : Fin F.numComponents → ℝ, h.HasBoxForm y d := by
  obtain ⟨ε, r, R, hε, hr, hR, ha, hsub⟩ := h.exists_subset_keptSet hK hKU
  have hyV : ∀ s : Canon.SingularSimplex M 2,
      range s ⊆ (F.toLink.keptSet ∅ Δ ψ σ ε r R)ᶜ → y s = 0 :=
    fun s hs => hyK s (hs.trans (compl_subset_compl.2 hsub))
  obtain ⟨G, hG⟩ := Link.exists_coboundaryOne_eq_of_dottedBall h.discs
    (comp_mem_relativeTwoCocycles hy h.ballMap)
  have hfree := h.isClosedOn_freeRegion hε hr ha hyV hG
  obtain ⟨hc1, hc2⟩ := collarRadius_mem hr
  obtain ⟨ρ, hρ⟩ := exists_between hc2
  obtain ⟨d, hd⟩ :=
    F.toLink.exists_eq_sum_linkingNumber_freeRegion h.tubes.1 hc1.le hρ hR hfree
  exact ⟨d, h.hasBoxForm_of_values hε hr hR ha hρ hy hyV hG hd⟩

/-- Any numbers are those of a cocycle with compact support in the handlebody. -/
theorem exists_cocycle_boxForm (h : F.IsOpenHandlebodyEmbedding ∅ τ Δ ψ σ)
    (d : Fin F.numComponents → ℝ) :
    ∃ y ∈ relativeTwoCocycles (∅ : Set M), (∃ K, IsCompact K ∧ K ⊆ handlebody F Δ ψ σ ∧
      ∀ s : Canon.SingularSimplex M 2, range s ⊆ Kᶜ → y s = 0) ∧ h.HasBoxForm y d := by
  have h0 : ∀ i ∈ (∅ : Finset (Fin F.numComponents)), F.framingNumber i = 0 := by simp
  obtain ⟨hc1, hc2⟩ := collarRadius_mem (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨ρ, hρ⟩ := exists_between hc2
  obtain ⟨ε, hε, ha, G, hG, hval⟩ := SpatialFramedLink.exists_isClosedOn_freeRegion h.tubes h.discs
    h0 (d := d) (by simp) ⟨hc1.le, hc2⟩ (le_refl (0 : ℝ))
  obtain ⟨y, hy, hyV, hyG⟩ := h.exists_cocycle hε one_lt_two le_rfl ha hG
  refine ⟨y, hy, ⟨_, h.isCompact_keptSet hε one_lt_two 0, ?_, hyV⟩,
    h.hasBoxForm_of_values hε one_lt_two le_rfl ha hρ hy hyV hyG
      fun γ hγ hc hp hout p hpe =>
        hval γ hγ hc hp (fun i hi t s z hz => hout i hi t s z ?_) ρ hρ p hpe⟩
  · rintro x (⟨q, hq, rfl⟩ | hx)
    · refine .inl ⟨q, ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.1).trans_lt hc2),
        fun hd' => hq.2 (self_subset_thickening hε _ hd')⟩, rfl⟩
    · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨i, q, rfl⟩)
  · linarith

omit [T2Space M] in
/-- On cocycles in box form the cup form is the linking form. -/
theorem cupEvaluation_eq_dotProduct [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] {o : ManifoldOrientation (𝓡 4) M}
    (h : F.IsOpenHandlebodyEmbedding ∅ τ Δ ψ σ) {c : singularChains M 4}
    (hc : IsFundamentalCycle o c)
    (hdeg : ∀ i, IsNullAway {h.handleBox h.tubeSign i (cubeCenter 4)}
      (c - pushChain (h.handleBox h.tubeSign i) 4 (cubeChain 4)))
    {y y' : Canon.SingularSimplex M 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles (∅ : Set M)) (hy' : y' ∈ relativeTwoCocycles (∅ : Set M))
    {d d' : Fin F.numComponents → ℝ} (hyd : h.HasBoxForm y d) (hyd' : h.HasBoxForm y' d') :
    cupEvaluation c y y' = d ⬝ᵥ (F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d' := by
  classical
  obtain ⟨V, -, hV, hXV, hcore, hyV, -, hbox⟩ := hyd
  obtain ⟨-, g, -, -, -, -, hnormal, -⟩ := hyd'
  set A := F.linkingMatrix.map (Int.cast : ℤ → ℝ)
  let e := (Fintype.equivFin {i // i ∉ (∅ : Finset (Fin F.numComponents))}).symm
  have hne : ∀ j, h.tubeSign j ≠ 0 := fun j => by
    rcases (h.linkingNumber_tubeMeridian j).1 with he | he <;> rw [he] <;> norm_num
  have hX : IsOpen (ψ '' F.toLink.dottedBall ∅ Δ ∪ ⋃ i, range (σ i)) := by
    rw [image_eq_range]
    exact h.isOpenEmbedding_ball.isOpen_range.union
      (isOpen_iUnion fun i => (h.isOpenEmbedding_handle i).isOpen_range)
  have hcocore : ∀ j, (ψ '' F.toLink.dottedBall ∅ Δ ∪ ⋃ i, range (σ i)) ∩
      closure (h.handleBox h.tubeSign j '' {w | offCocorePair w = 0}) ⊆
        h.handleBox h.tubeSign j '' {w | offCocorePair w = 0} := by
    rintro j q ⟨hq, hcl⟩
    have hsub : ∀ x ∈ h.handleBox h.tubeSign j '' {w | offCocorePair w = 0},
        ∃ z, x = σ j (0, z) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(boxMap (h.tubeSign j) w).2, congrArg (σ j)
        (Prod.ext (boxMap_fst_eq_zero_iff.2 hw) rfl)⟩
    rcases hq with hq | hq
    · rw [image_eq_range] at hq
      obtain ⟨x, hx, hxs⟩ := mem_closure_iff.1 hcl _ h.isOpenEmbedding_ball.isOpen_range hq
      obtain ⟨z, rfl⟩ := hsub x hxs
      obtain ⟨w, hw⟩ := hx
      exact absurd ⟨w, w.2, hw⟩ (h.core_notMem j (0, z) (by simp))
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hq
      by_cases hij : i = j
      · subst hij
        by_cases hp : p.1 = 0
        · have hm : p ∈ range (boxMap (h.tubeSign i)) := by
            rw [range_boxMap (hne i)]; exact ⟨by simp [hp], trivial⟩
          obtain ⟨w, rfl⟩ := hm
          exact ⟨w, boxMap_fst_eq_zero_iff.1 hp, rfl⟩
        · obtain ⟨x, ⟨q, hq, rfl⟩, hxs⟩ := mem_closure_iff.1 hcl _
            ((h.isOpenEmbedding_handle i).isOpenMap {p | p.1 ≠ 0}
              (isOpen_ne.preimage continuous_fst)) ⟨p, hp, rfl⟩
          obtain ⟨z, hz⟩ := hsub _ hxs
          exact absurd (congrArg Prod.fst (h.handle_injective i i _ _ hz).2) hq
      · obtain ⟨x, ⟨q, rfl⟩, hxs⟩ := mem_closure_iff.1 hcl _
          (h.isOpenEmbedding_handle i).isOpen_range (mem_range_self p)
        obtain ⟨z, hz⟩ := hsub _ hxs
        exact absurd (h.handle_injective i j _ _ hz).1 hij
  have key := cupEvaluation_eq_sum_of_boxes
    (k := Fintype.card {i // i ∉ (∅ : Finset (Fin F.numComponents))})
    (β := fun m => h.handleBox h.tubeSign (e m)) (A := (∅ : Set M))
    (fun m => h.isOpenEmbedding_handleBox _ (hne _)) hX hV hXV (empty_subset _)
    (fun m => hcocore (e m)) (fun m => hcore (e m))
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 4) (M := M) ▸ hc.1)
    (fun m => hdeg (e m)) hy hy' hyV
    (fun m => -(A *ᵥ d') (e m)) (fun m => -d (e m)) g
    (fun q hq => by
      obtain ⟨N, hN, hs⟩ := hnormal q hq
      refine ⟨N, hN, fun s hsN => (hs s hsN).trans ?_⟩
      rw [← e.sum_comp])
    (fun m => hbox (e m))
  rw [key]
  simp only [neg_mul_neg]
  rw [e.sum_comp (fun i : {i // i ∉ (∅ : Finset (Fin F.numComponents))} => d i * (A *ᵥ d') i),
    dotProduct]
  exact (Finset.sum_subtype Finset.univ (fun i => by simp) fun i => d i * (A *ᵥ d') i).symm

omit [T2Space M] in
/-- Cocycles which vanish off disjoint closed sets have cup form zero on a cycle. -/
theorem cupEvaluation_eq_zero_of_disjoint {K K' : Set M} (hK : IsClosed K) (hK' : IsClosed K')
    (hd : Disjoint K K') {a b : Canon.SingularSimplex M 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles (∅ : Set M)) (hb : b ∈ relativeTwoCocycles (∅ : Set M))
    (haK : ∀ s : Canon.SingularSimplex M 2, range s ⊆ Kᶜ → a s = 0)
    (hbK : ∀ s : Canon.SingularSimplex M 2, range s ⊆ K'ᶜ → b s = 0)
    {c : singularChains M 4} (hc : singularBoundary M 3 c ∈ chainsWithin (∅ : Set M) 3) :
    cupEvaluation c a b = 0 := by
  let U : Bool → Set M := fun t => if t then Kᶜ else K'ᶜ
  have hU : ∀ t, IsOpen (U t) := fun t => by
    cases t
    exacts [hK'.isOpen_compl, hK.isOpen_compl]
  have hcov : ∀ x, ∃ t, x ∈ U t := fun x => by
    by_cases hx : x ∈ K
    · exact ⟨false, Set.disjoint_left.1 hd hx⟩
    · exact ⟨true, hx⟩
  obtain ⟨r, hr⟩ := (eventually_iterate_subdivideChain_mem hU hcov c).exists
  rw [← cupEvaluation_iterate_subdivideChain ha hb hc r]
  refine evalChain_eq_zero_of_mem (fun s ⟨t, hs⟩ => ?_) hr
  have hsub := fun f : Fin (2 + 1) → Fin (4 + 1) => (range_restrictVertices_subset s f).trans hs
  cases t
  · exact mul_eq_zero_of_right _ (hbK _ (hsub _))
  · exact mul_eq_zero_of_left (haK _ (hsub _)) _

end ConjectureProofs.FramingDefect

end
