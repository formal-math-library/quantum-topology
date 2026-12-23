/-
Tests for `Canon.SurgeredRibbon.Equivalence`.
-/
import Canon.SurgeredRibbon.Equivalence
import Canon.Hopf.FDRep.Dual
import Canon.Hopf.RepSemiring
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.CGP.RoundLinkPresentation
import Canon.Lemmas.SurgeredRibbon.Isotopy
import Canon.Lemmas.SurgeredRibbon.Loop
import Canon.Lemmas.SurgeredRibbon.Number
import Canon.Lemmas.SurgeredRibbon.Surgery.Balanced
import Canon.Lemmas.SurgeredRibbon.Surgery.Parity
import Canon.SurgeredRibbon.Stabilization

/-!
# Tests for the equivalence of extended surgered ribbon graphs

* Real examples: a ribbon graph without surgery ribbons is equivalent to itself, through the
  identity of the 3-sphere; so is the surgery unknot with framing zero, through the manifold
  obtained by surgery on it.
* The relation is symmetric.
* The colours of the ribbons of the graph are invariants, so two unknots of different colours
  are not equivalent.
* The tubes of surgery ribbons have as many components as there are surgery ribbons: the empty
  tube is a tube of no diagram that has surgery ribbons.
* The example of the source: an extended surgered ribbon graph is equivalent to its balanced
  stabilizations, also over the representations of a Hopf algebra.
* The signature: the numbers of surgery ribbons of equivalent graphs have the same parity, so the
  empty graph with one round surgery ribbon framed `1`, whose surgery gives the cube back, is not
  equivalent to the empty graph.
-/

section

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff Topology

universe v u

namespace RibbonGraphB

namespace EquivalenceSanity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

/-- The empty tube is a surgery tube of a diagram without surgery ribbons. -/
theorem isSurgeryTube_emptyTube (R : ESRG.Rep P A B) (h : R.ribbons = ∅) :
    R.IsSurgeryTube CGP.emptyTube := by
  refine ⟨Diagram.void Boundary.empty_pts Boundary.empty_pts, Equiv.refl _, ?_, fun i => i.elim0⟩
  rw [h]
  exact R.graph.isSurgeryLink_void

/-- Real example. A ribbon diagram without surgery ribbons is equivalent to itself: surgery on
the empty link leaves the 3-sphere and the graph as they are. -/
theorem ofRep_self (R : ESRG.Rep P A B) (h : R.ribbons = ∅) : ESRG.Equivalent.OfRep R R :=
  ⟨_, inferInstance, inferInstance, inferInstance, Manifold.sphereOrientation 3, 0, 0,
    CGP.emptyLink, CGP.emptyLink, CGP.emptyTube, CGP.emptyTube, id, id,
    isSurgeryTube_emptyTube R h, isSurgeryTube_emptyTube R h, CGP.isSurgeryMap_id_emptyTube,
    CGP.isSurgeryMap_id_emptyTube, fun _ _ => rfl, rfl, rfl⟩

/-- Real example with surgery. There is a diagram with one surgery ribbon, the unknot with
framing zero, beside the empty graph, and it is equivalent to itself. -/
theorem exists_ofRep_self_surgery (P : Set C) (X : C) :
    ∃ R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty,
      R.ribbons ≠ ∅ ∧ R.IsSurgeryTube CGP.roundLinkTube ∧ ESRG.Equivalent.OfRep R R := by
  obtain ⟨M, _, _, _, o, φ, T, -, hφ, -⟩ := CGP.exists_isSurgeryPresentation_roundLinkTube X
  have hL : (Diagram.void Boundary.empty_pts Boundary.empty_pts :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).IsSurgeryLink
      (Diagram.roundAnnulus X true).figure.bands (Diagram.roundAnnulus X true) := by
    refine ⟨rfl, ?_, rfl⟩
    rw [Diagram.void_support]
    exact empty_disjoint _
  let R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty :=
    ⟨(Diagram.void Boundary.empty_pts Boundary.empty_pts,
      (Diagram.roundAnnulus X true).figure.bands), fun r => r.elim0, _, hL⟩
  have ht : R.IsSurgeryTube CGP.roundLinkTube :=
    ⟨Diagram.roundAnnulus X true, Equiv.refl _, hL, fun i => by
      rw [Subsingleton.elim i 0]
      exact CGP.isAnnulusOf_roundLinkTube X true _⟩
  refine ⟨R, ?_, ht, ⟨M, inferInstance, inferInstance, inferInstance, o, _, _, _, _, _, _, φ, φ,
    ht, ht, hφ, hφ, fun _ _ => rfl, rfl, rfl⟩⟩
  intro h
  have h1 : (Diagram.roundAnnulus X true).figure.1 = ∅ := by
    by_contra h2
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 h2
    exact notMem_empty (w.1, (1 : ℝ) • w.2.1, w.2.2.1)
      (h ▸ (⟨w, hw, 1, one_ne_zero, rfl⟩ : _ ∈ (Diagram.roundAnnulus X true).figure.bands))
  exact one_ne_zero ((Diagram.figure_fst_eq_empty_iff _).1 h1)

/-- The equivalence is symmetric. -/
theorem equivalent_symm {t t' : ESRG P A B} (h : t.Equivalent t') : t'.Equivalent t := by
  obtain ⟨R, R', ⟨M, _, _, _, o, n, n', L, L', Tb, Tb', φ, φ', h1, h2, h3, h4, h5, h6, h7⟩,
    hR, hR'⟩ := h
  exact ⟨R', R, ⟨M, inferInstance, inferInstance, inferInstance, o, n', n, L', L, Tb', Tb, φ', φ,
    h2, h1, h4, h3, fun x hx => (h5 x hx).symm, h6.symm, h7.symm⟩, hR', hR⟩

/-- Isotopic ribbon diagrams with surgery ribbons have the same colours on their graphs. -/
theorem range_colouring_eq_of_isotopic {R R' : ESRG.Rep P A B} (h : R.Isotopic R') :
    range R.graph.colouring.ribbon = range R'.graph.colouring.ribbon := by
  induction h with
  | rel R R' h =>
    obtain ⟨H, Λ, Λ', E, E', -, -, -, -, -, hg⟩ | ⟨-, hD⟩ := h
    · rw [R.graph.range_colouring_ribbon, R'.graph.range_colouring_ribbon,
        show R'.graph.figure.1 = (R.graph.figure.map (H 1)).1 from (congrArg Prod.fst hg :)]
      simp only [Figure.map, image_image]
    · exact (congrArg (fun d : Σ Γ : RibbonGraphB, Γ.Colouring C => range d.2.ribbon)
        hD.isDeformationStep.colouring_eq).symm
  | refl R => rfl
  | symm R R' _ ih => exact ih.symm
  | trans R R' R'' _ _ ih ih' => exact ih.trans ih'

/-- Invariant. Equivalent extended surgered ribbon graphs have the same colours on the ribbons
of their graphs. -/
theorem range_colouring_eq (R R' : ESRG.Rep P A B)
    (h : ESRG.Equivalent (Quot.mk _ R : ESRG P A B) (Quot.mk _ R')) :
    range R.graph.colouring.ribbon = range R'.graph.colouring.ribbon := by
  obtain ⟨S, S', ⟨M, _, _, _, o, n, n', L, L', Tb, Tb', φ, φ', -, -, -, -, -, hfig, -⟩,
    hS, hS'⟩ := h
  rw [← range_colouring_eq_of_isotopic (ESRG.Rep.esrg_eq_iff.1 hS),
    ← range_colouring_eq_of_isotopic (ESRG.Rep.esrg_eq_iff.1 hS'),
    S.graph.range_colouring_ribbon, S'.graph.range_colouring_ribbon]
  have h1 := congrArg (fun F => (fun w => w.2.2.2) '' F.1) hfig
  simpa [Figure.image, image_image] using h1

/-- Failing example. Two unknots with different colours are not equivalent. -/
theorem exists_not_equivalent (hA : A.pts = ∅) (hB : B.pts = ∅) (X Y : C) (hXY : X ≠ Y) :
    ∃ R R' : ESRG.Rep (Set.univ : Set C) A B, R.ribbons = ∅ ∧ R'.ribbons = ∅ ∧
      R.graph = Diagram.loop hA hB X true ∧ R'.graph = Diagram.loop hA hB Y true ∧
      ¬ ESRG.Equivalent (Quot.mk _ R : ESRG (Set.univ : Set C) A B) (Quot.mk _ R') := by
  let R : ESRG.Rep (Set.univ : Set C) A B :=
    ⟨(Diagram.loop hA hB X true, ∅), fun _ => mem_univ _, _, Diagram.isSurgeryLink_void _⟩
  let R' : ESRG.Rep (Set.univ : Set C) A B :=
    ⟨(Diagram.loop hA hB Y true, ∅), fun _ => mem_univ _, _, Diagram.isSurgeryLink_void _⟩
  refine ⟨R, R', rfl, rfl, rfl, rfl, fun h => hXY ?_⟩
  have h1 : range (Diagram.loop hA hB X true : Diagram A B).colouring.ribbon =
      range (Diagram.loop hA hB Y true : Diagram A B).colouring.ribbon :=
    range_colouring_eq R R' h
  have h2 : X ∈ range (Diagram.loop hA hB X true : Diagram A B).colouring.ribbon :=
    ⟨(0 : Fin 1), rfl⟩
  rw [h1] at h2
  obtain ⟨r, hr⟩ := h2
  exact hr.symm

/-- Failing example. The empty tube is no surgery tube of a diagram with surgery ribbons. -/
theorem not_isSurgeryTube_emptyTube (R : ESRG.Rep P A B) (h : R.ribbons ≠ ∅) :
    ¬ R.IsSurgeryTube CGP.emptyTube := by
  rintro ⟨Λ, e, hΛ, -⟩
  refine h ?_
  rw [← hΛ.2.2]
  have h0 : Λ.figure.1 = ∅ := (Diagram.figure_fst_eq_empty_iff Λ).2 (by
    simpa using (Fintype.card_congr e).symm)
  simp [Figure.bands, h0]

/-- The image of the figure of a diagram in a manifold depends only on the map near the diagram. -/
theorem image_figure_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : Diagram A B) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hD : D.support ⊆ N)
    {f g : ℝ × ℝ × ℝ → M} (h : EqOn f g N) :
    Figure.image (𝓡 3) f D.figure = Figure.image (𝓡 3) g D.figure := by
  have h₁ : ∀ z ∈ D.figure.1, f =ᶠ[𝓝 z.1] g := fun z hz =>
    h.eventuallyEq_of_mem (hN.mem_nhds (hD (D.fst_mem_support_of_mem_figure hz)))
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · rw [(h₁ z hz).mfderiv_eq, (h₁ z hz).eq_of_nhds]
  · refine exists_congr fun w₀ => and_congr_right ?_
    rintro ⟨c, rfl⟩
    rw [show f ∘ (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)).1 =
      g ∘ (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)).1 from
      funext fun q => h (hD (D.plaque_mem_support c q.2))]

/-- The example of the source. A balanced stabilization, the insertion of two split unknots with the
framings `1` and `-1`, gives an equivalent ribbon diagram with surgery ribbons. -/
theorem ofRep_of_isBalancedStabilization {R R' : ESRG.Rep P A B}
    (h : ESRG.IsBalancedStabilization.OfRep R R') : ESRG.Equivalent.OfRep R R' := by
  obtain ⟨hg, q, q', ρ, ρ', hρ, hρ', hq, hq', hd, hb, hr⟩ := h
  obtain ⟨Λ, hΛ⟩ := R.exists_link
  obtain ⟨Λ', N, M, _, _, _, o, L, L', T, T', φ, φ', h0, hF, hbands, hT, hT', hφ, hφ', hN, hFN, he,
    ho, hσ⟩ := exists_surgery_balanced Λ hΛ.1 hρ hρ' hq hq' hd R.graph.isCompact_support.isClosed
      (by rwa [hΛ.support_eq]) hΛ.2.1
  refine ⟨M, _, _, _, o, _, _, L, L', T, T', φ, φ', ⟨Λ, Equiv.refl _, hΛ, hT⟩,
    ⟨Λ', Equiv.refl _, ⟨h0, hg ▸ hF, ?_⟩, hT'⟩, hφ, hφ', ho, ?_, hσ⟩
  · rw [hbands, hΛ.2.2, hr]
  · rw [hg]
    exact image_figure_eq _ hN hFN fun p hp => he p hp

/-- The example of the source. An extended surgered ribbon graph is equivalent to its balanced
stabilizations. -/
theorem equivalent_of_isBalancedStabilization {t t' : ESRG P A B}
    (h : t.IsBalancedStabilization t') : t.Equivalent t' := by
  obtain ⟨R, R', h, hR, hR'⟩ := h
  exact ⟨R, R', ofRep_of_isBalancedStabilization h, hR, hR'⟩

/-- Invariant. Equivalent extended surgered ribbon graphs have numbers of surgery ribbons of the
same parity, as their linking matrices have the same nullity and the same signature. -/
theorem even_add_ribbons {R R' : ESRG.Rep P A B}
    (h : ESRG.Equivalent (Quot.mk _ R : ESRG P A B) (Quot.mk _ R'))
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : R.graph.IsSurgeryLink R.ribbons Λ) (hΛ' : R'.graph.IsSurgeryLink R'.ribbons Λ') :
    Even (Λ.graph.ribbons + Λ'.graph.ribbons) := by
  obtain ⟨S, S', ⟨M, _, _, _, o, n, n', L, L', T, T', φ, φ', ⟨W, e, hW, -⟩, ⟨W', e', hW', -⟩,
    hφ, hφ', -, -, hσ⟩, hS, hS'⟩ := h
  rw [← (ESRG.Rep.esrg_eq_iff.1 hS).ribbons_link_eq hW hΛ,
    ← (ESRG.Rep.esrg_eq_iff.1 hS').ribbons_link_eq hW' hΛ']
  have h1 : n = W.graph.ribbons := by simpa using Fintype.card_congr e
  have h2 : n' = W'.graph.ribbons := by simpa using Fintype.card_congr e'
  rw [← h1, ← h2]
  exact hφ.even_add_of_signature_eq hφ' hσ

/-- Failing example, which rests on the signature alone. The empty ribbon graph with one surgery
ribbon, a round one with the framing `1`, is not equivalent to the empty ribbon graph without
surgery ribbons, though the surgery gives the same cube. -/
theorem exists_not_equivalent_round (hA : A.pts = ∅) (hB : B.pts = ∅) (P : Set C) :
    ∃ R R' : ESRG.Rep P A B, R.graph = Diagram.void hA hB ∧ R.ribbons = ∅ ∧
      R'.graph = Diagram.void hA hB ∧
      R'.ribbons = roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1 ∧
      ¬ ESRG.Equivalent (Quot.mk _ R : ESRG P A B) (Quot.mk _ R') := by
  have hv := (Diagram.void hA hB : Diagram A B).isSurgeryLink_void
  have hL : (Diagram.void hA hB : Diagram A B).IsSurgeryLink
      (roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1)
      (Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts _ (by norm_num)
        ESRG.Rep.closedBall_left_subset 1 (𝟙_ C) true) :=
    ⟨rfl, by rw [Diagram.void_support]; exact empty_disjoint _,
      Diagram.bands_figure_twistLoop _ _ _ _ _ _ _ _⟩
  exact ⟨⟨(Diagram.void hA hB, ∅), fun r => r.elim0, _, hv⟩,
    ⟨(Diagram.void hA hB, _), fun r => r.elim0, _, hL⟩, rfl, rfl, rfl, rfl,
    fun h => Nat.not_even_one (even_add_ribbons h hv hL)⟩

/-- The setting of the source. Let `U` be a Hopf algebra over a field, let `L` be a set of its
finite-dimensional representations, and let `P` consist of the representations whose class lies in
the subsemiring `R(L)` generated by `L`. For every member `X` of `L` the annulus labelled `X`
without surgery ribbons is equivalent to the same annulus with two split round surgery ribbons of
framings `1` and `-1` beside it. -/
theorem exists_equivalent_rep {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (L : Set (Hopf.FDRep k U)) {A B : Boundary (Hopf.FDRep k U)} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (X : Hopf.FDRep k U) (hX : X ∈ L) (ε : Bool) :
    ∃ R R' : ESRG.Rep {V : Hopf.FDRep k U |
        Hopf.RepSemiring.mk V ∈ Subsemiring.closure (Hopf.RepSemiring.mk '' L)} A B,
      R.graph = Diagram.loop hA hB X ε ∧ R.ribbons = ∅ ∧ R'.graph = Diagram.loop hA hB X ε ∧
      R'.ribbons = roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1 ∪
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) (-1) ∧
      ESRG.Equivalent (Quot.mk _ R : ESRG _ A B) (Quot.mk _ R') := by
  let R : ESRG.Rep {V : Hopf.FDRep k U |
      Hopf.RepSemiring.mk V ∈ Subsemiring.closure (Hopf.RepSemiring.mk '' L)} A B :=
    ⟨(Diagram.loop hA hB X ε, ∅), fun _ => Subsemiring.subset_closure ⟨X, hX, rfl⟩, _,
      Diagram.isSurgeryLink_void _⟩
  have hslab : ∀ p ∈ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons,
      1 / 4 < p.1 ∧ p.1 < 3 / 4 := fun p hp => by
    have hp' : p ∈ (Diagram.loop hA hB X ε : Diagram A B).support :=
      hp.resolve_right fun ⟨z, hz, _⟩ => notMem_empty z hz
    obtain ⟨_, s, -, rfl⟩ := (Diagram.mem_support_iff_of_coupons_eq_zero rfl).1 hp'
    show (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4
    norm_num
  obtain ⟨R', hg, hr⟩ := R.exists_adjoin_round_of_slab hslab 1 (-1)
  have hr' := hr
  rw [show R.ribbons = ∅ from rfl, empty_union] at hr'
  exact ⟨R, R', rfl, rfl, hg, hr', R, R', ofRep_of_isBalancedStabilization ⟨hg, _, _, _, _,
    by norm_num, by norm_num, ESRG.Rep.closedBall_left_subset, ESRG.Rep.closedBall_right_subset,
    ESRG.Rep.disjoint_closedBall_left_right, ESRG.Rep.disjoint_closedBall_of_slab hslab, hr⟩,
    rfl, rfl⟩

end EquivalenceSanity

end RibbonGraphB

end
