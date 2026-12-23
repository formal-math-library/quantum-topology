/-
Moves at an edge change the turning at a triangle by one.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.ArcTurning
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.RimArc
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.RimTurning

/-!
# Turnings under edge moves

A move of the cells of a triangle, fixed off one edge and at its ends and keeping the fibres over
the arc of the edge, changes the turning of every bijection by a fixed sign times its own turning
on the arc.  So, when it turns once, its iterates and those of its inverse raise and lower the
turning by one at each step, and some iterate makes it zero.

## Main results

* `HandleCalculus.exists_rimTurning_iterate`: the change under the iterates.
* `HandleCalculus.exists_eq_zero_of_iterate`: an iterate that makes the turning zero.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet)
open scoped Real

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'}

/-- **Moves by one.**  The iterates of a move at an edge that turns once and those of its inverse
change the turning at the triangle by opposite units at each step. -/
theorem exists_rimTurning_iterate (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    {X : Set E} {X' : Set F} (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X') {f : E → F}
    {σ e : Finset E} {v w : E} (hσ : σ ∈ K.faces) (hσc : σ.card = 3) (hσX : (σ : Set E) ⊆ X)
    (hσ' : σ.image f ∈ K'.faces) (hσX' : ((σ.image f : Finset F) : Set F) ⊆ X')
    (hf : InjOn f (σ : Set E))
    (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ)
    (hmax' : ∀ τ ∈ K'.faces, σ.image f ⊆ τ → (τ : Set F) ⊆ X' → τ = σ.image f)
    (hec : e.card = 2) (heσ : e ⊆ σ) (hev : e = {v, w})
    {γ : ℝ → E} (hγ : MarkedSphere.IsLoopParam γ
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})))
    {p : E} (hp : p ∈ chainSet (derived K c hc) c₁ (upChains K c σ)) (hpc : p ≠ c σ)
    {ν' : F → ℂ}
    (hν : ContinuousOn ν' (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hνi : InjOn ν' (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hν0 : ν' (c' (σ.image f)) = 0)
    {U : Set E} (hU : ∀ τ ∈ K.faces, τ ⊂ σ → dualCell (derived K c hc) c₁ {c σ, c τ} ⊆ U)
    {R R' : E → E}
    (hR : ∀ T ∈ ({R, R'} : Set (E → E)), ContinuousOn T U ∧ MapsTo T U U ∧ InjOn T U ∧
      ∀ τ ∈ K.faces, τ ⊂ σ →
        MapsTo T (dualCell (derived K c hc) c₁ {c σ, c τ})
          (dualCell (derived K c hc) c₁ {c σ, c τ}) ∧
        (∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}, T x ∈ X ↔ x ∈ X) ∧
        (τ ≠ e → EqOn T id (dualCell (derived K c hc) c₁ {c σ, c τ})))
    (hfib : ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
      (splitMap σ hc₁ (R x)).1 = (splitMap σ hc₁ x).1)
    (hinv : ∀ τ ∈ K.faces, τ ⊂ σ → ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}, R' (R x) = x)
    (hturn : ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) →
      BijOn γ (Icc 0 1) (chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c e ∈ a}) →
      ∀ p ∈ chainSet (derived K c hc) c₁ (upChains K c σ), p ≠ c σ →
      ∀ x : unitInterval → E, (∀ t, x t ∈ dualCell (derived K c hc) c₁ {c σ, c e} ∧
        splitMap σ hc₁ (x t) = (γ t, p)) →
      ∀ ν : E → ℂ, ContinuousOn ν (chainSet (derived K c hc) c₁ (upChains K c σ)) →
        InjOn ν (chainSet (derived K c hc) c₁ (upChains K c σ)) → ν (c σ) = 0 →
        Complex.logChange (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) = 2 * π * Complex.I ∨
        Complex.logChange (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) = -(2 * π * Complex.I))
    {H : E → F} (hH : ContinuousOn H U) (hHi : InjOn H U)
    (hHJ : ∀ τ ∈ K.faces, τ ⊂ σ → MapsTo H (dualCell (derived K c hc) c₁ {c σ, c τ})
      (dualCell (derived K' c' hc') c₁' {c' (σ.image f), c' (τ.image f)}))
    (hHX : ∀ τ ∈ K.faces, τ ⊂ σ → ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ},
      H x ∈ X' ↔ x ∈ X) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ k : ℕ,
      rimTurning hc₁ hc₁' σ (σ.image f) ν' (H ∘ R^[k]) γ p =
        rimTurning hc₁ hc₁' σ (σ.image f) ν' H γ p + k * δ ∧
      rimTurning hc₁ hc₁' σ (σ.image f) ν' (H ∘ R'^[k]) γ p =
        rimTurning hc₁ hc₁' σ (σ.image f) ν' H γ p - k * δ := by
  set rim := chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})
  set up := chainSet (derived K c hc) c₁ (upChains K c σ)
  set inv := invFunOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ})
  have he : e ∈ K.faces := K.down_closed hσ heσ (Finset.card_pos.1 (by omega))
  have heσ' : e ⊂ σ := heσ.ssubset_of_ne fun h ↦ by rw [h] at hec; omega
  have hv : ({v} : Finset E) ∈ K.faces ∧ ({v} : Finset E) ⊂ σ ∧ ({v} : Finset E) ≠ e := by
    have hve : ({v} : Finset E) ⊆ e := by simp [hev]
    refine ⟨K.down_closed he hve (Finset.singleton_nonempty v), ?_, fun h ↦ by simp [← h] at hec⟩
    exact (hve.trans heσ).ssubset_of_ne fun h ↦ by simp [← h] at hσc
  -- the arc
  obtain ⟨γe, hγe, hγb, hγ0, hγ1⟩ := exists_edgeArc (hc := hc) hσ hσc hec heσ hev hc₁
  let a : unitInterval → E := fun t ↦ γe t
  have ha : Continuous a := hγe.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hai : Injective a := fun s t h ↦ Subtype.ext (hγb.injOn s.2 t.2 h)
  have harc : ∀ t, a t ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} := fun t ↦ hγb.mapsTo t.2
  have hsub : chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} ⊆ rim :=
    chainSet_mono fun r hr ↦ ⟨hr.1, fun h ↦ heσ'.ne (hc.injOn he hσ
      (Finset.mem_singleton.1 ((mem_singleton_iff.1 h) ▸ hr.2)))⟩
  have hend0 : a 0 ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c {v} ∈ r} := by
    show γe 0 ∈ _
    rw [hγ0]
    exact ((lowRim_inter_vertex (hc := hc) hσ hσc hec heσ hev hc₁).symm.subset rfl).2
  obtain ⟨ε, hε, hmoved⟩ := hγ.exists_sign_logChange_moved (F := E) ha hai fun t ↦ hsub (harc t)
  -- a bijection with the properties of `H`
  let Good : (E → F) → Prop := fun G ↦ ContinuousOn G U ∧ InjOn G U ∧
    ∀ τ ∈ K.faces, τ ⊂ σ → MapsTo G (dualCell (derived K c hc) c₁ {c σ, c τ})
      (dualCell (derived K' c' hc') c₁' {c' (σ.image f), c' (τ.image f)}) ∧
      ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}, G x ∈ X' ↔ x ∈ X
  have hgood : ∀ G, Good G → ∀ S ∈ ({R, R'} : Set (E → E)), Good (G ∘ S) := by
    rintro G ⟨hGc, hGi, hGJ⟩ S hS
    obtain ⟨hSc, hSU, hSi, hSJ⟩ := hR S hS
    refine ⟨hGc.comp hSc hSU, hGi.comp hSi hSU, fun τ hτ hτσ ↦
      ⟨(hGJ τ hτ hτσ).1.comp (hSJ τ hτ hτσ).1, fun x hx ↦ ?_⟩⟩
    exact ((hGJ τ hτ hτσ).2 _ ((hSJ τ hτ hτσ).1 hx)).trans ((hSJ τ hτ hτσ).2.1 x hx)
  have hspec : ∀ G, Good G →
      ContinuousOn (rimValue hc₁ hc₁' σ (σ.image f) ν' G) (rim ×ˢ up) ∧
      ∀ q ∈ rim ×ˢ up, rimValue hc₁ hc₁' σ (σ.image f) ν' G q = 0 → q.2 = c σ := by
    rintro G ⟨hGc, -, hGJ⟩
    have hc'σ : c' (σ.image f) ∈
        chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f)) := by
      exact chainSet_mono (sep_subset _ _)
        ((chainSet_upChains_of_maximal hσ' hc₁' hσX' hmax').symm.subset rfl)
    exact rimValue_spec hc₁ hc₁' ν' G hσ hK hK' hσ' hfull hσX hmax hfull' hσX' hmax' hGc
      (fun τ hτ hτσ ↦ ⟨hU τ hτ hτσ, fun x hx ↦ dualCell_anti (by simp) ((hGJ τ hτ hτσ).1 hx),
        fun x hx ↦ ((hGJ τ hτ hτσ).2 x hx).1⟩)
      hν fun z hz h0 ↦ hνi hz hc'σ (h0.trans hν0.symm)
  let chg : (E → F) → ℂ := fun G ↦
    Complex.logChange fun t : unitInterval ↦ rimValue hc₁ hc₁' σ (σ.image f) ν' G (γ t, p)
  -- the moved point
  let r : E → E := fun y ↦ (splitMap σ hc₁ (R (inv (y, p)))).2
  have hptR : ∀ y ∈ rim, splitMap σ hc₁ (R (inv (y, p))) = (y, r y) ∧ r y ∈ up ∧ r y ≠ c σ ∧
      R (inv (y, p)) ∈ dualCell (derived K c hc) c₁ {c σ} ∧ inv (y, p) ∈ U ∧
      (y ∉ range a → r y = p) := by
    intro y hy
    obtain ⟨τ, hτ, hτσ, hyτ⟩ := exists_face_of_mem_lowRim hc₁ hσ hy
    obtain ⟨hx, hxe⟩ := invFunOn_mem_junction hc₁ hσ hτ hτσ.le hyτ hp
    obtain ⟨hmaps, hiff, hfix⟩ := (hR R (by simp)).2.2.2 τ hτ hτσ
    have hfst : (splitMap σ hc₁ (R (inv (y, p)))).1 = y := by
      by_cases hτe : τ = e
      · subst hτe
        exact (hfib _ hx).trans (congrArg Prod.fst hxe)
      · rw [hfix hτe hx]
        exact congrArg Prod.fst hxe
    have hb := dualCell_anti (by simp : ({c σ} : Finset E) ⊆ {c σ, c τ}) (hmaps hx)
    refine ⟨Prod.ext hfst rfl, (splitMap_mem_arc hc₁ hσ hτ hτσ.le (hmaps hx)).2, fun h ↦ hpc ?_, hb,
      hU τ hτ hτσ hx, fun hya ↦ ?_⟩
    · have hX := (hiff _ hx).1 ((splitMap_snd_eq_iff hc₁ hσ hfull hσX hmax hb).1 h)
      exact (congrArg Prod.snd hxe).symm.trans ((splitMap_snd_eq_iff hc₁ hσ hfull hσX hmax
        (dualCell_anti (by simp) hx)).2 hX)
    · have hτe : τ ≠ e := fun h ↦ hya <| by
        obtain ⟨t, ht, rfl⟩ := hγb.surjOn (h ▸ hyτ)
        exact ⟨⟨t, ht⟩, rfl⟩
      show (splitMap σ hc₁ (R (inv (y, p)))).2 = p
      rw [hfix hτe hx]
      exact congrArg Prod.snd hxe
  have hrend : ∀ t, (t = 0 ∨ t = 1) → r (a t) = p := by
    have key : ∀ u, u ∈ e → ∀ t : unitInterval, a t = c₁ {c σ, c e, c {u}} →
        a t ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c {u} ∈ r} → r (a t) = p := by
      intro u hu t _ hat
      have hue : ({u} : Finset E) ⊆ e := Finset.singleton_subset_iff.2 hu
      have huf := K.down_closed he hue (Finset.singleton_nonempty u)
      have hune : ({u} : Finset E) ≠ e := fun h ↦ by simp [← h] at hec
      have huσ : ({u} : Finset E) ⊂ σ := (Finset.ssubset_of_subset_of_ssubset hue heσ')
      obtain ⟨hx, hxe⟩ := invFunOn_mem_junction hc₁ hσ huf huσ.le hat hp
      show (splitMap σ hc₁ (R (inv (a t, p)))).2 = p
      rw [((hR R (by simp)).2.2.2 _ huf huσ).2.2 hune hx]
      exact congrArg Prod.snd hxe
    rintro t (rfl | rfl)
    · exact key v (by simp [hev]) 0 hγ0 hend0
    · refine key w (by simp [hev]) 1 hγ1 ?_
      show γe 1 ∈ _
      rw [hγ1]
      exact ((lowRim_inter_vertex (hc := hc) (v := w) (w := v) hσ hσc hec heσ
        (by rw [hev, Finset.pair_comm]) hc₁).symm.subset rfl).2
  have hinvc : ContinuousOn inv (chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ up) := by
    have hb := isPiecewiseAffineBijOn_splitMap_dualCell hσ hK hc₁
    exact hb.bijOn.image_eq ▸ Jordan.continuousOn_invFunOn
      (GluingSpines.isCompact_of_isCompactPolyhedron
        (isCompactPolyhedron_dualCell (finite_derived hK)))
      hb.isPiecewiseAffineOn.1 hb.bijOn.injOn
  have hrc : ContinuousOn r rim := by
    have h₁ : ContinuousOn (fun y ↦ inv (y, p)) rim :=
      hinvc.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨chainSet_mono sdiff_subset hy, hp⟩
    exact continuous_snd.comp_continuousOn
      ((isPiecewiseAffineBijOn_splitMap_dualCell hσ hK hc₁).isPiecewiseAffineOn.1.comp
        ((hR R (by simp)).1.comp h₁ fun y hy ↦ (hptR y hy).2.2.2.2.1) fun y hy ↦ (hptR y hy).2.2.2.1)
  let L : (E → F) → ℂ := fun G ↦
    Complex.logChange fun t ↦ rimValue hc₁ hc₁' σ (σ.image f) ν' G (a 0, r (a t))
  have hchg : ∀ G, Good G → chg (G ∘ R) = chg G + ε * L G := by
    intro G hG
    obtain ⟨hcont, hne⟩ := hspec G hG
    have hcomp : ∀ s : unitInterval, rimValue hc₁ hc₁' σ (σ.image f) ν' (G ∘ R) (γ s, p) =
        rimValue hc₁ hc₁' σ (σ.image f) ν' G (γ s, r (γ s)) := fun s ↦ by
      obtain ⟨h1, -, -, h4, -⟩ := hptR (γ s) (hγ.image ▸ mem_image_of_mem γ s.2)
      have h2 := invFunOn_splitMap hc₁ hσ h4
      rw [h1] at h2
      simp only [rimValue, comp_apply]
      rw [h2]
    show Complex.logChange _ = _
    rw [funext hcomp]
    exact hmoved _ (up \ {c σ}) p r (hcont.mono (prod_mono_right sdiff_subset))
      (fun q hq h ↦ hq.2.2 (hne q ⟨hq.1, hq.2.1⟩ h)) ⟨hp, hpc⟩ hrc
      (fun y hy ↦ ⟨(hptR y hy).2.1, (hptR y hy).2.2.1⟩) (fun y hy ↦ (hptR y hy).2.2.2.2.2)
      (hrend 0 (.inl rfl)) (hrend 1 (.inr rfl))
  have hL : ∀ G, Good G → L G = 2 * π * Complex.I ∨ L G = -(2 * π * Complex.I) := by
    intro G hG
    obtain ⟨hcont, -⟩ := hspec G hG
    have hx : ∀ t : unitInterval, inv (γe t, p) ∈ dualCell (derived K c hc) c₁ {c σ, c e} ∧
        splitMap σ hc₁ (inv (γe t, p)) = (γe t, p) := fun t ↦
      invFunOn_mem_junction hc₁ hσ he heσ (harc t) hp
    have ha0 : a 0 ∈ rim := hsub (harc 0)
    refine hturn γe hγe hγb p hp hpc (fun t ↦ inv (γe t, p)) hx
      (fun q ↦ rimValue hc₁ hc₁' σ (σ.image f) ν' G (a 0, q))
      (hcont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨ha0, hq⟩) ?_ ?_
    · have heim : (e.image f).card = 2 ∧ e.image f ⊆ σ.image f ∧ e.image f = {f v, f w} :=
        ⟨by rw [Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.2 heσ)), hec],
          Finset.image_subset_image heσ, by simp [hev]⟩
      have hσ'c : (σ.image f).card = 3 := by rw [Finset.card_image_of_injOn hf, hσc]
      have hone := lowRim_inter_vertex (hc := hc') hσ' hσ'c heim.1 heim.2.1 heim.2.2 hc₁'
      have hpt : ∀ q ∈ up, inv (a 0, q) ∈ U ∧ inv (a 0, q) ∈ dualCell (derived K c hc) c₁ {c σ} ∧
          G (inv (a 0, q)) ∈ dualCell (derived K' c' hc') c₁' {c' (σ.image f)} ∧
          (splitMap (σ.image f) hc₁' (G (inv (a 0, q)))).1 =
            c₁' {c' (σ.image f), c' (e.image f), c' {f v}} ∧
          splitMap σ hc₁ (inv (a 0, q)) = (a 0, q) := by
        intro q hq
        obtain ⟨hx₁, hxe⟩ := invFunOn_mem_junction hc₁ hσ he heσ (harc 0) hq
        obtain ⟨hx₂, -⟩ := invFunOn_mem_junction hc₁ hσ hv.1 hv.2.1.le hend0 hq
        have h₁ := (hG.2.2 e he heσ').1 hx₁
        have h₂ := (hG.2.2 _ hv.1 hv.2.1).1 hx₂
        refine ⟨hU e he heσ' hx₁, dualCell_anti (by simp) hx₁, dualCell_anti (by simp) h₁, ?_, hxe⟩
        rw [Finset.image_singleton] at h₂
        exact hone.subset ⟨(splitMap_mem_arc hc₁' hσ' (K'.down_closed hσ' heim.2.1
            (Finset.card_pos.1 (by omega))) heim.2.1 h₁).1,
          (splitMap_mem_arc hc₁' hσ' (K'.down_closed hσ' (by
              simpa using ⟨v, hv.2.1.le (Finset.mem_singleton_self v), rfl⟩)
            (Finset.singleton_nonempty _)) (by
              simpa using ⟨v, hv.2.1.le (Finset.mem_singleton_self v), rfl⟩) h₂).1⟩
      intro q hq q' hq' heq
      obtain ⟨hqU, -, hqB, hqf, hqe⟩ := hpt q hq
      obtain ⟨hqU', -, hqB', hqf', hqe'⟩ := hpt q' hq'
      have hb' := isPiecewiseAffineBijOn_splitMap_dualCell hσ' hK' hc₁'
      have h' : G (inv (a 0, q)) = G (inv (a 0, q')) := hb'.bijOn.injOn hqB hqB'
        (Prod.ext (hqf.trans hqf'.symm)
          (hνi (hb'.bijOn.mapsTo hqB).2 (hb'.bijOn.mapsTo hqB').2 heq))
      have := congrArg (splitMap σ hc₁) (hG.2.1 hqU hqU' h')
      rw [hqe, hqe'] at this
      exact (Prod.ext_iff.1 this).2
    · have hc'σ : c σ ∈ up := chainSet_mono (sep_subset _ _)
        ((chainSet_upChains_of_maximal hσ hc₁ hσX hmax).symm.subset rfl)
      obtain ⟨hx₁, hxe⟩ := invFunOn_mem_junction hc₁ hσ he heσ (harc 0) hc'σ
      have hX : inv (a 0, c σ) ∈ X := (splitMap_snd_eq_iff hc₁ hσ hfull hσX hmax
        (dualCell_anti (by simp) hx₁)).1 (congrArg Prod.snd hxe)
      have hX' := ((hG.2.2 e he heσ').2 _ hx₁).2 hX
      show ν' (splitMap (σ.image f) hc₁' (G (inv (a 0, c σ)))).2 = 0
      rw [(splitMap_snd_eq_iff hc₁' hσ' hfull' hσX' hmax'
        (dualCell_anti (by simp) ((hG.2.2 e he heσ').1 hx₁))).2 hX', hν0]
  -- iterates
  have hG : Good H := ⟨hH, hHi, fun τ hτ hτσ ↦ ⟨hHJ τ hτ hτσ, hHX τ hτ hτσ⟩⟩
  have hiter : ∀ S ∈ ({R, R'} : Set (E → E)), ∀ k : ℕ, Good (H ∘ S^[k]) := by
    intro S hS k
    induction k with
    | zero => exact hG
    | succ k ih =>
      rw [iterate_succ, ← comp_assoc]
      exact hgood _ ih S hS
  -- only the values over the end matter for the sign
  have hLeq : ∀ G, ∀ S ∈ ({R, R'} : Set (E → E)), L (G ∘ S) = L G := by
    intro G S hS
    refine congrArg Complex.logChange (funext fun t ↦ ?_)
    obtain ⟨hx, -⟩ := invFunOn_mem_junction hc₁ hσ hv.1 hv.2.1.le hend0
      (hptR (a t) (hsub (harc t))).2.1
    simp only [rimValue, comp_apply]
    rw [((hR S hS).2.2.2 _ hv.1 hv.2.1).2.2 hv.2.2 hx]
    rfl
  have hback : ∀ G, chg ((G ∘ R') ∘ R) = chg G := by
    intro G
    refine congrArg Complex.logChange (funext fun s ↦ ?_)
    obtain ⟨τ, hτ, hτσ, hyτ⟩ :=
      exists_face_of_mem_lowRim hc₁ hσ (hγ.image ▸ mem_image_of_mem γ s.2 : γ s ∈ rim)
    simp only [rimValue, comp_apply]
    rw [hinv τ hτ hτσ _ (invFunOn_mem_junction hc₁ hσ hτ hτσ.le hyτ hp).1]
  have hLiter : ∀ S ∈ ({R, R'} : Set (E → E)), ∀ k : ℕ, L (H ∘ S^[k]) = L H := by
    intro S hS k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ, ← comp_assoc, hLeq _ S hS, ih]
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ε * L H = δ * (2 * π * Complex.I) := by
    rcases hε with rfl | rfl <;> rcases hL H hG with h | h <;> rw [h]
    · exact ⟨1, .inl rfl, by simp⟩
    · exact ⟨-1, .inr rfl, by simp⟩
    · exact ⟨-1, .inr rfl, by simp⟩
    · exact ⟨1, .inl rfl, by simp⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, chg H = n * (2 * π * Complex.I) := by
    obtain ⟨hcont, hne⟩ := hspec H hG
    have hmem : ∀ s : unitInterval, ((γ s, p) : E × E) ∈ rim ×ˢ up := fun s ↦
      ⟨hγ.image ▸ mem_image_of_mem γ s.2, hp⟩
    refine Complex.exists_int_logChange (hcont.comp_continuous
      ((hγ.pl.1.comp_continuous continuous_subtype_val fun s ↦ s.2).prodMk continuous_const) hmem)
      (fun s h ↦ hpc (hne _ (hmem s) h)) ?_
    show rimValue hc₁ hc₁' σ (σ.image f) ν' H (γ ((0 : unitInterval) : ℝ), p) = _
    rw [Set.Icc.coe_zero, hγ.closed, Set.Icc.coe_one]
  have hsteps : ∀ k : ℕ, chg (H ∘ R^[k]) = chg H + k * (ε * L H) ∧
      chg (H ∘ R'^[k]) = chg H - k * (ε * L H) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ, iterate_succ, ← comp_assoc, ← comp_assoc]
      refine ⟨?_, ?_⟩
      · rw [hchg _ (hiter R (by simp) k), ih.1, hLiter R (by simp) k]
        push_cast
        ring
      · have h := hchg _ (hgood _ (hiter R' (by simp) k) R' (by simp))
        rw [hback, hLeq _ R' (by simp), hLiter R' (by simp) k, ih.2] at h
        push_cast
        linear_combination -h
  refine ⟨δ, hδ, fun k ↦ ⟨?_, ?_⟩⟩ <;> simp only [rimTurning]
  · rw [Complex.logTurns_eq (show chg H = _ from hn), Complex.logTurns_eq (n := n + k * δ)]
    show chg (H ∘ R^[k]) = _
    rw [(hsteps k).1, hn, hδL]
    push_cast
    ring
  · rw [Complex.logTurns_eq (show chg H = _ from hn), Complex.logTurns_eq (n := n - k * δ)]
    show chg (H ∘ R'^[k]) = _
    rw [(hsteps k).2, hn, hδL]
    push_cast
    ring

/-- Of two families of iterates that change an integer by opposite units at each step, one makes
it zero. -/
theorem exists_eq_zero_of_iterate {A : Type*} {w : A → ℤ} {u u' : ℕ → A} {n δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) (hu : ∀ k : ℕ, w (u k) = n + k * δ)
    (hu' : ∀ k : ℕ, w (u' k) = n - k * δ) : w (u n.natAbs) = 0 ∨ w (u' n.natAbs) = 0 := by
  rw [hu, hu']
  rcases hδ with rfl | rfl <;> omega

end HandleCalculus
