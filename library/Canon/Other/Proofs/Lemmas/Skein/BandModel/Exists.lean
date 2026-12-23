import Canon.Other.Proofs.Lemmas.Skein.BandModel.PieceGraph
import Mathlib.GroupTheory.Finiteness
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.UnitInterval

/-!
# A band graph that carries the fundamental group

An oriented surface, with or without boundary, that is connected by paths and whose fundamental
group is finitely generated contains a band graph such that every loop at one of its vertices is
homotopic to a path along its edges.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A path between junctions which, with their connecting paths, follows the edges. -/
def IsCarried (G : BandData F) {P : Finset F} {vz : P → Fin G.numVertices}
    (δ : ∀ p : P, Path (p : F) (G.center (vz p))) {x y : F} (p : Path x y) : Prop :=
  ∃ (hx : x ∈ P) (hy : y ∈ P) (γ : Path (G.center (vz ⟨x, hx⟩)) (G.center (vz ⟨y, hy⟩))),
    G.Follows γ ∧ γ.Homotopic ((δ ⟨x, hx⟩).symm.trans (p.trans (δ ⟨y, hy⟩)))

namespace IsCarried

variable {G : BandData F} {P : Finset F} {vz : P → Fin G.numVertices}
  {δ : ∀ p : P, Path (p : F) (G.center (vz p))} {x y z : F}

/-- Paths with the same points are carried alike. -/
theorem congr {x' y' : F} {p : Path x y} {q : Path x' y'} (h : IsCarried G δ p)
    (hpq : ∀ t, p t = q t) : IsCarried G δ q := by
  obtain rfl : x = x' := by simpa using hpq 0
  obtain rfl : y = y' := by simpa using hpq 1
  rwa [← Path.ext (funext hpq)]

/-- Being carried depends only on the homotopy class. -/
theorem of_homotopic {p q : Path x y} (h : IsCarried G δ p) (hpq : q.Homotopic p) :
    IsCarried G δ q := by
  obtain ⟨hx, hy, γ, hγ, hh⟩ := h
  exact ⟨hx, hy, γ, hγ, hh.trans ((Path.Homotopic.refl _).hcomp
    ((hpq.symm).hcomp (Path.Homotopic.refl _)))⟩

/-- The constant path at a junction is carried. -/
theorem refl (hx : x ∈ P) : IsCarried G δ (Path.refl x) := by
  refine ⟨hx, hx, Path.refl _, .refl _ (Path.Homotopic.refl _), ?_⟩
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.symm_trans]

/-- The reverse of a carried path is carried. -/
theorem symm {p : Path x y} (h : IsCarried G δ p) : IsCarried G δ p.symm := by
  obtain ⟨hx, hy, γ, hγ, hh⟩ := h
  refine ⟨hy, hx, γ.symm, .symm hγ, hh.symm₂.trans ?_⟩
  simp only [Path.trans_symm, Path.symm_symm]
  exact Path.Homotopic.symm ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩

/-- The join of carried paths is carried. -/
theorem trans {p : Path x y} {q : Path y z} (hp : IsCarried G δ p) (hq : IsCarried G δ q) :
    IsCarried G δ (p.trans q) := by
  obtain ⟨hx, hy, γ, hγ, hh⟩ := hp
  obtain ⟨_, hz, γ', hγ', hh'⟩ := hq
  refine ⟨hx, hz, γ.trans γ', .trans hγ hγ' (Path.Homotopic.refl _), ?_⟩
  rw [← Path.Homotopic.Quotient.eq] at hh hh' ⊢
  rw [Path.Homotopic.Quotient.mk_trans, hh, hh']
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (δ ⟨y, hy⟩)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end IsCarried

/-- An oriented path-connected surface with finitely generated fundamental group has a band graph
along whose edges runs every loop at one of its vertices, up to homotopy. -/
theorem exists_bandGraph_carriesLoops [T2Space F] [PathConnectedSpace F]
    (o : ManifoldOrientation I F) (hE : finrank ℝ E = 2) {x₀ : F}
    (hfg : Group.FG (FundamentalGroup F x₀)) :
    ∃ (G : BandData F) (v : Fin G.numVertices), IsBandGraph o G ∧ CarriesLoops G v := by
  classical
  obtain ⟨gens, hgen, hfin⟩ := Group.fg_iff.1 hfg
  have := hfin.to_subtype
  choose loop hloop using fun g : gens =>
    Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.1)
  -- cut the generating loops into short pieces
  choose W φ hW hxW _ using fun x : F => exists_isPiece o hE (x := x) univ_mem
  choose t ht₀ htm hN ht using fun g : gens =>
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun x => loop g ⁻¹' W x)
      (fun x => (hW x).isOpen.preimage (loop g).continuous)
      fun u _ => mem_iUnion.2 ⟨loop g u, hxW _⟩
  choose cell hcell using ht
  choose N hN using hN
  let κ := Σ g : gens, Fin (N g)
  let P : Finset F := insert x₀
    (Set.Finite.toFinset (Set.finite_range fun i : Σ g : gens, Fin (N g + 1) =>
      loop i.1 (t i.1 i.2)))
  have hmem : ∀ (g : gens) (k : ℕ), k ≤ N g → loop g (t g k) ∈ P := fun g k hk =>
    Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 ⟨⟨g, k, Nat.lt_succ_of_le hk⟩, rfl⟩)
  let pa : κ → P := fun i => ⟨_, hmem i.1 i.2 i.2.2.le⟩
  let pb : κ → P := fun i => ⟨_, hmem i.1 (i.2 + 1) i.2.2⟩
  let α : ∀ i : κ, Path (pa i : F) (pb i) := fun i =>
    (linePath (t i.1 i.2) (t i.1 (i.2 + 1))).map (loop i.1).continuous
  obtain ⟨G, vz, δ, hG, hpieces⟩ := exists_bandGraph_of_pieces (o := o) hE P pa pb α
    (fun i => W (cell i.1 i.2)) (fun i => φ (cell i.1 i.2)) (fun i => hW _) (by
      rintro i _ ⟨τ, rfl⟩
      have hle : (t i.1 i.2 : ℝ) ≤ t i.1 (i.2 + 1) := htm i.1 (Nat.le_succ _)
      refine hcell i.1 i.2 ⟨?_, ?_⟩
      · show (t i.1 i.2 : ℝ) ≤ _ + _
        nlinarith [τ.2.1]
      · show (t i.1 i.2 : ℝ) + _ ≤ _
        nlinarith [τ.2.1, τ.2.2])
  have hx₀ : x₀ ∈ P := Finset.mem_insert_self _ _
  refine ⟨G, vz ⟨x₀, hx₀⟩, hG, ?_⟩
  -- the generating loops are carried
  have hgood : ∀ g : gens, IsCarried G δ (loop g) := by
    intro g
    have hk : ∀ k, k ≤ N g → IsCarried G δ ((linePath (t g 0) (t g k)).map (loop g).continuous) :=
        by
      intro k
      induction k with
      | zero =>
        intro _
        exact (IsCarried.refl (hmem g 0 (Nat.zero_le _))).congr fun τ => by simp [linePath]
      | succ k ih =>
        intro hk
        obtain ⟨γ, hγ, hh⟩ := hpieces ⟨g, k, hk⟩
        have hpiece : IsCarried G δ ((linePath (t g k) (t g (k + 1))).map (loop g).continuous) :=
          ⟨hmem g k (Nat.le_of_succ_le hk), hmem g (k + 1) hk, γ, hγ, hh⟩
        refine ((ih (Nat.le_of_succ_le hk)).trans hpiece).of_homotopic ?_
        rw [← Path.map_trans]
        have : SimplyConnectedSpace unitInterval := simplyConnectedSpace_Icc zero_le_one
        exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, (loop g).continuous⟩
    refine (hk (N g) le_rfl).congr fun τ => ?_
    rw [Path.map_coe, comp_apply]
    congr 1
    apply Subtype.ext
    simp [linePath, ht₀ g, hN g (N g) le_rfl]
  -- hence every loop at the base point
  have hall : ∀ g : FundamentalGroup F x₀, ∀ p : Path x₀ x₀,
      Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath g → IsCarried G δ p := by
    intro g
    have hg : g ∈ Subgroup.closure gens := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      exact fun p hp => (hgood ⟨g, hg⟩).of_homotopic
        (Path.Homotopic.Quotient.exact (hp.trans (hloop ⟨g, hg⟩).symm))
    | one =>
      exact fun p hp => (IsCarried.refl hx₀).of_homotopic (Path.Homotopic.Quotient.exact hp)
    | mul g g' _ _ hg hg' =>
      intro p hp
      obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      obtain ⟨q', hq'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g')
      refine ((hg' q' hq').trans (hg q hq)).of_homotopic (Path.Homotopic.Quotient.exact ?_)
      show Path.Homotopic.Quotient.mk p = _
      rw [Path.Homotopic.Quotient.mk_trans, hq, hq', hp]
      rfl
    | inv g _ hg =>
      intro p hp
      obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      refine (hg q hq).symm.of_homotopic (Path.Homotopic.Quotient.exact ?_)
      show Path.Homotopic.Quotient.mk p = _
      rw [Path.Homotopic.Quotient.mk_symm, hq, hp]
      rfl
  intro γ
  let d := δ ⟨x₀, hx₀⟩
  obtain ⟨_, _, γ', hγ', hh⟩ := hall _ ((d.trans γ).trans d.symm) rfl
  refine hγ'.of_homotopic (Path.Homotopic.symm (hh.trans ?_))
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, d,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (δ ⟨x₀, hx₀⟩))),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Canon.Skein.BandModel
