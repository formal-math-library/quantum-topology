/-
The existence of charged D-triangulations.
-/
import Canon.QuantumHyperbolic.StateSum.Statements
import Canon.Lemmas.QuantumHyperbolic.ChargeExists
import Canon.Lemmas.TopManifold.Closed
import Canon.QuantumHyperbolic.StateSum.Proofs.Absorption
import Canon.QuantumHyperbolic.StateSum.Proofs.Gluing
import Canon.QuantumHyperbolic.StateSum.Proofs.Idealizable

/-!
# Quantum hyperbolic invariants: proofs

A tame link in a closed connected oriented 3-manifold is a union of edges through all vertices of
some triangulation by a simplicial complex. The order of the vertices is a branching, an
idealizable cocycle exists as the ends of every edge differ, and an integral charge as every
vertex link is a sphere and every vertex is on two edges of the link.

## Main results

* `QuantumHyperbolic.exists_dTriangulation_proved`
-/

noncomputable section

open scoped Manifold unitInterval
open Set TuraevViro

namespace QuantumHyperbolic

open Manifold3

universe u

open scoped Classical in
/-- A Hamiltonian link of a glued triangulation with ordered vertices has an integral charge. -/
theorem exists_isIntegralCharge {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (μ : TopManifold.ROrientation ℤ 3 M)
    {W : Weights M ℕ} (P : VertexMaps W) (hfin : W.faces.Finite) {H : Finset (Finset ℕ)}
    {L : Set M} (hH : IsLinkEdges W H L)
    (h2 : ∀ a, {a} ∈ W.faces → (H.filter (a ∈ ·)).card = 2)
    {T : Finset (Finset ℕ)} (hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4)
    {G : GluedTetrahedra M} {v : G.Tet → Fin 4 → ℕ} (hv : ∀ t, StrictMono (v t))
    (hinj : ∀ t t', Finset.univ.image (v t) = Finset.univ.image (v t') → t = t')
    (hsurj : ∀ s, s ∈ T ↔ ∃ t, Finset.univ.image (v t) = s)
    (hglue : ∀ f b, b ≠ (G.side (f, false)).2 →
      v (G.side (f, true)).1 (G.perm f b) = v (G.side (f, false)).1 b)
    (hedge : ∀ t t' (s s' : TetEdge),
      G.edge t s = G.edge t' s' ↔ s.1.image (v t) = s'.1.image (v t')) :
    ∃ c, IsIntegralCharge G
      {e | ∃ t s, G.edge t s = e ∧ s.1.image (v t) ∈ H} c := by
  obtain ⟨htri, hconn, -, hchi, ε, hε, hsign⟩ := exists_sphereLinks P hT μ hfin
  have hv' : ∀ t, Function.Injective (v t) := fun t => (hv t).injective
  have : Nonempty M := inferInstance
  obtain ⟨c, hopp, hone, htot, heven⟩ := exists_charge_of_finset T (fun t ht => ((hT t).1 ht).2)
    htri ε hε hsign hconn hchi (H : Set (Finset ℕ)) (fun a ⟨t, ht, ha⟩ => by
      rw [← h2 a (W.mono t ((hT t).1 ht).1 _ (Finset.singleton_subset_iff.2 ha)
        (Finset.singleton_nonempty a))]
      refine Finset.card_bij (fun b _ => {a, b}) (fun b hb => ?_) (fun b hb b' _ he => ?_)
        fun e he => ?_
      · simp only [Finset.mem_filter, Finset.mem_coe] at hb ⊢
        exact ⟨hb.2.2.2, Finset.mem_insert_self a _⟩
      · have := he ▸ (show b ∈ ({a, b} : Finset ℕ) by simp)
        simpa [(Finset.mem_filter.1 hb).2.1] using this
      · obtain ⟨heH, hae⟩ := Finset.mem_filter.1 he
        obtain ⟨t', ht', het, htc⟩ := P.exists_tetrahedron (hH.mem_faces e heH)
        obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show (e.erase a).card = 1 by
          rw [Finset.card_erase_of_mem hae, hH.card_eq_two _ heH])
        have heb : e = {a, b} := by rw [← hb, Finset.insert_erase hae]
        have hbe : b ≠ a ∧ b ∈ e := Finset.mem_erase.1 (hb ▸ Finset.mem_singleton_self b)
        have hmem : t' ∈ T := (hT t').2 ⟨ht', htc⟩
        exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t', hmem, het hbe.2⟩, hbe.1,
          ⟨t', hmem, het hae, het hbe.2⟩, heb ▸ heH⟩, heb.symm⟩)
  have himg : ∀ t, Finset.univ.image (v t) ∈ T := fun t => (hsurj _).2 ⟨t, rfl⟩
  refine ⟨fun t s => c (Finset.univ.image (v t)) (s.1.image (v t)),
    fun t s s' hd => ?_, fun t a => ?_, fun e => ?_, fun m _ tet enter leave s hloop hs => ?_⟩
  · have hs' : s'.1 = Finset.univ \ s.1 := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h => Finset.disjoint_left.1 hd h hx⟩)
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), s.2, s'.2]; simp)
    show c _ _ = c _ _
    rw [hs', Finset.image_sdiff _ _ (hv' t)]
    exact (hopp _ (himg t) _ (Finset.image_subset_image (Finset.subset_univ _))
      ((Finset.card_image_of_injective _ (hv' t)).trans s.2)).symm
  · rw [← hone _ (himg t) (v t a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))]
    refine Finset.sum_bij (fun s _ => s.1.image (v t)) (fun s hs => ?_)
      (fun s _ s' _ h => Subtype.ext (Finset.image_injective (hv' t) h)) (fun r hr => ?_)
      fun s _ => rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.image_subset_image (Finset.subset_univ _),
          (Finset.card_image_of_injective _ (hv' t)).trans s.2⟩,
        Finset.mem_image_of_mem _ (Finset.mem_filter.1 hs).2⟩
    · obtain ⟨hr, har⟩ := Finset.mem_filter.1 hr
      obtain ⟨hsub', hr2⟩ := Finset.mem_powersetCard.1 hr
      obtain ⟨r', -, rfl⟩ := Finset.subset_image_iff.1 hsub'
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 har
      rw [Finset.card_image_of_injective _ (hv' t)] at hr2
      exact ⟨⟨r', hr2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv' t hxa ▸ hx⟩, rfl⟩
  · obtain ⟨⟨t₀, s₀⟩, rfl⟩ := Quot.exists_rep e
    change ∑ x ∈ Finset.univ.filter (fun x : G.Tet × TetEdge =>
      G.edge x.1 x.2 = G.edge t₀ s₀), _ = _
    set r := s₀.1.image (v t₀)
    have hr : r.card = 2 := (Finset.card_image_of_injective _ (hv' t₀)).trans s₀.2
    have heq : ∀ t (s : TetEdge), G.edge t s = G.edge t₀ s₀ ↔ s.1.image (v t) = r := fun t s =>
      hedge t t₀ s s₀
    refine ((Finset.sum_bij (fun x _ => Finset.univ.image (v x.1)) (fun x hx => ?_)
      (fun x hx x' hx' h => ?_) (fun t ht => ?_) fun x hx => ?_).trans (htot r hr
        ⟨_, himg t₀, Finset.image_subset_image (Finset.subset_univ _)⟩)).trans
      (if_congr ?_ rfl rfl)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨himg x.1, (heq x.1 x.2).1 hx.2 ▸ Finset.image_subset_image (Finset.subset_univ _)⟩
    · have h1 : x.1 = x'.1 := hinj _ _ h
      refine Prod.ext h1 (Subtype.ext (Finset.image_injective (hv' x.1) ?_))
      rw [(heq x.1 x.2).1 (Finset.mem_filter.1 hx).2, h1,
        (heq x'.1 x'.2).1 (Finset.mem_filter.1 hx').2]
    · obtain ⟨ht, hrt⟩ := Finset.mem_filter.1 ht
      obtain ⟨i, rfl⟩ := (hsurj t).1 ht
      obtain ⟨r', -, hr'⟩ := Finset.subset_image_iff.1 hrt
      have hr'2 : r'.card = 2 := by rw [← Finset.card_image_of_injective _ (hv' i), hr', hr]
      exact ⟨(i, ⟨r', hr'2⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, (heq _ _).2 hr'⟩, rfl⟩
    · show c _ _ = c _ _
      rw [(heq x.1 x.2).1 (Finset.mem_filter.1 hx).2]
    · show r ∈ H ↔ ∃ t s, G.edge t s = G.edge t₀ s₀ ∧ s.1.image (v t) ∈ H
      exact ⟨fun h => ⟨t₀, s₀, rfl, h⟩, fun ⟨t, s, h, h'⟩ => (heq t s).1 h ▸ h'⟩
  · have hside : ∀ f, (Finset.univ.image (v (G.side (f, false)).1)).erase
          (v (G.side (f, false)).1 (G.side (f, false)).2) =
        (Finset.univ.image (v (G.side (f, true)).1)).erase
          (v (G.side (f, true)).1 (G.side (f, true)).2) := fun f => by
      have herase' : Finset.univ.erase (G.perm f (G.side (f, false)).2) =
          (Finset.univ.erase (G.side (f, false)).2).image (G.perm f) := by
        rw [Finset.image_erase (G.perm f).injective, Finset.image_univ_equiv]
      rw [← Finset.image_erase (hv' _), ← Finset.image_erase (hv' _), ← G.perm_apex f, herase',
        Finset.image_image]
      have hfun : ∀ b ∈ Finset.univ.erase (G.side (f, false)).2,
          v (G.side (f, true)).1 (G.perm f b) = v (G.side (f, false)).1 b :=
        fun b hb => hglue f b (Finset.mem_erase.1 hb).1
      exact (Finset.image_congr hfun).symm
    have hpass : ∀ i, Finset.univ.image (v (tet i)) ≠ Finset.univ.image (v (tet (i + 1))) ∧
        (Finset.univ.image (v (tet i))).erase (v (tet i) (leave i)) =
          (Finset.univ.image (v (tet (i + 1)))).erase (v (tet (i + 1)) (enter (i + 1))) := by
      intro i
      obtain ⟨-, f, b, h1, h2'⟩ := hloop i
      have he : (Finset.univ.image (v (tet i))).erase (v (tet i) (leave i)) =
          (Finset.univ.image (v (tet (i + 1)))).erase (v (tet (i + 1)) (enter (i + 1))) := by
        have := hside f
        cases b
        · rw [Bool.not_false] at h2'
          rwa [h1, h2'] at this
        · rw [Bool.not_true] at h2'
          rw [h1, h2'] at this
          exact this.symm
      refine ⟨fun h => ?_, he⟩
      have ht : tet i = tet (i + 1) := hinj _ _ h
      rw [← ht] at he h2'
      have hl : leave i = enter (i + 1) := hv' _ (by
        by_contra hne
        exact (Finset.notMem_erase (v (tet i) (leave i)) _) (he.symm ▸ Finset.mem_erase.2
          ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      have := G.side.injective (h1.trans (hl ▸ h2'.symm))
      simpa using congrArg Prod.snd this
    have hsi : ∀ i, ((Finset.univ.image (v (tet i))).erase (v (tet i) (enter i))).erase
        (v (tet i) (leave i)) = (s i).1.image (v (tet i)) := fun i => by
      rw [← Finset.image_erase (hv' _), ← Finset.image_erase (hv' _)]
      refine congrArg _ (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => (hs i).2 (h ▸ hx), fun h => (hs i).1 (h ▸ hx)⟩
      · rw [(s i).2, Finset.card_erase_of_mem (by simp [(hloop i).1.symm]),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
    have := heven m (fun i => Finset.univ.image (v (tet i))) (fun i => v (tet i) (enter i))
      (fun i => v (tet i) (leave i)) fun i => ⟨himg _,
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (hv' _).ne (hloop i).1, (hpass i).1, (hpass i).2⟩
    convert this using 3 with i
    convert (hsi i).symm

/-- Every triple of a closed connected oriented 3-manifold, a non-empty tame link and a character
has a charged D-triangulation.

Route: the source's pieces are a distinguished triangulation (Lemma `existadapte`), which is made
quasi-regular (Proposition `existqr`), a total ordering branching, Lemma `esistenza` and Theorem
`chargeex`. The triangulation is built by `QuantumHyperbolic.IsTameLink.exists_isLinkEdges` and made
Hamiltonian by `QuantumHyperbolic.exists_hamiltonian_isLinkEdges`; departure: this replaces the
source's construction from adapted spines and bubble moves by a simplicial complex, whose edges have
distinct ends, stellar subdivisions of edges and triangle moves
(`Manifold3.VertexMaps.exists_triangleMove`), glued by `QuantumHyperbolic.exists_gluedTetrahedra`.
The branching is the order of the vertices. Lemma `esistenza` is
`SpineCalculus.exists_idealizable_cocycle`, by generic gauges as there. Theorem `chargeex`, which
the source takes from Neumann's combinatorics, is `QuantumHyperbolic.exists_charge_of_finset`;
departure: it is proved directly for simplicial complexes whose vertex links are spheres
(`QuantumHyperbolic.exists_sphereLinks`). -/
theorem exists_dTriangulation_proved {W : Type u} [TopologicalSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsClosedManifold 3 W) (_μ : TopManifold.ROrientation ℤ 3 W) {L : Set W}
    (hL : IsTameLink L) (hne : L.Nonempty) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    Nonempty (DTriangulation W L ρ) := by
  classical
  have := hW.compactSpace
  have := hW.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hW
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W₀, P₀, H₀, hfin₀, hH₀⟩ := hL.exists_isLinkEdges fun y =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  obtain ⟨B, P, H, hfin, hH, h2⟩ := exists_hamiltonian_isLinkEdges _μ hne P₀ hfin₀ hH₀
  set T := hfin.toFinset.filter fun t => t.card = 4
  have hT : ∀ t, t ∈ T ↔ t ∈ B.faces ∧ t.card = 4 := fun t => by simp [T]
  obtain ⟨htri, hconn, hfan, -, -⟩ := exists_sphereLinks P hT _μ hfin
  obtain ⟨G, hG, v, hv, hinj, hsurj, hglue, hedge, hpt, hrange⟩ :=
    exists_gluedTetrahedra P hT htri hconn hfan
  obtain ⟨c, hc⟩ := exists_isIntegralCharge _μ P hfin hH h2 hT hv hinj hsurj hglue hedge
  have hcor : ∀ t a b, B.weight (v t b) (corner G hG t a) = (Pi.single a 1 : Fin 4 → ℝ) b :=
    fun t a b => hpt t _ b
  have hne' : ∀ t a b, a ≠ b → corner G hG t a ≠ corner G hG t b := fun t a b hab h => by
    have := hcor t a a
    rw [h, hcor] at this
    simp [hab] at this
  obtain ⟨z, hz, hρ, hinf, hfull⟩ := SpineCalculus.exists_idealizable_cocycle G hG hne' ρ
  have hedgemem : ∀ e ∈ H, ∃ t a b, ∃ hab : ({a, b} : Finset (Fin 4)).card = 2,
      ({a, b} : Finset (Fin 4)).image (v t) = e ∧
        range (edgePath G hG t a b) = B.closedFace e := by
    intro e he
    obtain ⟨s, hs, hes, hsc⟩ := P.exists_tetrahedron (hH.mem_faces e he)
    obtain ⟨t, rfl⟩ := (hsurj s).1 ((hT s).2 ⟨hs, hsc⟩)
    obtain ⟨r, -, rfl⟩ := Finset.subset_image_iff.1 hes
    have hr : r.card = 2 := by
      rw [← Finset.card_image_of_injective _ (hv t).injective, hH.card_eq_two _ he]
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hr
    refine ⟨t, a, b, hr, rfl, ?_⟩
    rw [hrange, Finset.image_insert, Finset.image_singleton]
  refine ⟨{
    tri := G
    not_ideal := hG
    corner_ne := hne'
    H := {e | ∃ t s, G.edge t s = e ∧ s.1.image (v t) ∈ H}
    link_eq := ?_
    corner_mem := fun t a => ?_
    rank := fun _ => 1
    isBranching := fun f b d hb hd => ?_
    z := z
    isCocycle := hz
    represents := hρ
    ne_infty := fun t j => hinf t _ _
    full := fun t j k hjk => hfull t _ _ _ ((Equiv.injective _).ne hjk)
    charge := c
    isIntegralCharge := hc }⟩
  · rw [← hH.iUnion_eq]
    ext p
    simp only [mem_iUnion₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, hp⟩
      obtain ⟨t, a, b, hab, himg, hr⟩ := hedgemem e he
      exact ⟨t, a, b, hab, ⟨t, _, rfl, himg.symm ▸ he⟩, hr.symm ▸ hp⟩
    · rintro ⟨t, a, b, hab, ⟨t', s', he, hH'⟩, hp⟩
      have himg := (hedge _ _ _ _).1 he
      rw [hrange] at hp
      exact ⟨_, hH', himg.symm ▸ by rwa [Finset.image_insert, Finset.image_singleton]⟩
  · have hva : {v t a} ∈ B.faces := B.mono _ ((hT _).1 ((hsurj _).2 ⟨t, rfl⟩)).1 _
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.singleton_nonempty _)
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (H.filter (v t a ∈ ·)).card by
      rw [h2 _ hva]; norm_num)
    obtain ⟨heH, hae⟩ := Finset.mem_filter.1 he
    rw [← hH.iUnion_eq]
    refine mem_iUnion₂.2 ⟨e, heH, fun x hx => ?_⟩
    have hsum : B.weight (v t a) (corner G hG t a) = 1 := by rw [hcor, Pi.single_eq_same]
    by_contra hxe
    have hxa : x ≠ v t a := fun h => hxe (h ▸ hae)
    have h1 := B.sum_carrier (corner G hG t a)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (show {x, v t a} ⊆ B.carrier (corner G hG t a) from Finset.insert_subset hx
        (Finset.singleton_subset_iff.2 (B.mem_carrier.2 (by rw [hsum]; exact one_pos))))
      fun y _ _ => B.weight_nonneg y (corner G hG t a)
    rw [Finset.sum_pair hxa, h1, hsum] at hle
    linarith [B.mem_carrier.1 hx]
  · simp only [Equiv.Perm.one_apply]
    rw [← (hv _).lt_iff_lt, ← (hv (G.side (f, false)).1).lt_iff_lt, hglue f b hb, hglue f d hd]

end QuantumHyperbolic

end
