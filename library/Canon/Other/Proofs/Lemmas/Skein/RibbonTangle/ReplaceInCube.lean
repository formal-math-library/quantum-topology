import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FramedRealisation
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.RowFraming

/-!
# Replacing the diagram shown in a cube

A graph that shows a sliced diagram in the cube of a chart, with no free end in the column, can be
changed in the cube alone so that it shows any other diagram with the same ends there.

## Main results

* `Canon.Skein.ShowsInCube.exists_replace_of_tangle`, `Canon.Skein.ShowsInCube.exists_replace`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s t : List (TangleEnd κ)} {o : ManifoldOrientation I M}

namespace ShowsInCube

variable {φ : Space → M} {G : EmbeddedRibbonGraph κ Coupon I M}
  {d : SlicedTangle κ Coupon s t} {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : SpacePicture κ Coupon} (h : ShowsInCube φ G d δ x x' P)
  (hφ : IsPositiveEmbedding o φ)

include h hφ

/-- A point of a strand in the column is strictly inside the cube or on a row. -/
theorem ribbonSet_cases {z : Space} (hz : z ∈ columnBox (-(1 + δ)) (1 + δ))
    (hG : φ z ∈ (RibbonPicture.ofGraph G).ribbonSet) :
    (|z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1) ∨
      (z ∈ columnBox (-(1 + δ)) (-1) ∧ ∃ j, z = !₂[x j, z 1, 0]) ∨
      (z ∈ columnBox 1 (1 + δ) ∧ ∃ j, z = !₂[x' j, z 1, 0]) := by
  obtain ⟨e, he, hez⟩ := hG
  obtain ⟨p, hp, rfl⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).subset
    (show e ∈ _ from ⟨he, (show e.framed.proj = φ z from hez).symm ▸ mem_image_of_mem φ hz⟩)
  obtain rfl : p.framed.proj = z := hφ.1.injective hez
  rcases mem_closedBox_or_of_mem_columnBox hz with hm | hm | hm
  · exact .inl (h.isDrawing.1 _ (.inl ⟨p, ⟨hp, hm⟩, rfl⟩))
  · exact .inr (.inl ⟨hm, h.below.exists_place ⟨p, hp, rfl⟩ hm⟩)
  · exact .inr (.inr ⟨hm, h.above.exists_place ⟨p, hp, rfl⟩ hm⟩)

variable {l : List (TangleEnd κ)} {y : Fin l.length → ℝ} {b c : ℝ} (hrow : IsStraightRow P l y b c)
  (hb : -(1 + δ) ≤ b) (hc : c ≤ 1 + δ) {W : Fin l.length → ℝ → Space}
  (hW : ∀ j, ∀ w ∈ Icc b c, ∀ p ∈ P.ribbons, p.framed.proj = !₂[y j, w, 0] → p.framed.2 = W j w)

include hrow hb hc hW

/-- The decorated points of the graph over a row are given by the framing field of the row. -/
theorem mem_ribbons_row_iff {q : RibbonPoint κ I M} (hq : q.framed.proj ∈ φ '' columnBox b c) :
    q ∈ (RibbonPicture.ofGraph G).ribbons ↔ ∃ j, ∃ w ∈ Icc b c, ∃ r : ℝ, 0 < r ∧
      q = (tangentMap (𝓡 3) I φ ⟨!₂[y j, w, 0], W j w⟩,
        tangentMap (𝓡 3) I φ ⟨!₂[y j, w, 0], r • !₂[0, rowSign (l.get j), 0]⟩, (l.get j).1) := by
  have hinj := hφ.1.injective
  have hcol := columnBox_subset hb hc
  have hpin : ∀ p ∈ P.ribbons, p.direction.proj = p.framed.proj := fun p hp => by
    obtain ⟨⟨e, u, -, r, -, he⟩, -⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset
      (mem_image_of_mem _ hp)
    exact hinj ((congrArg (fun v => (RibbonPoint.direction v).proj) he).trans
      (congrArg (fun v => (RibbonPoint.framed v).proj) he).symm)
  have hform : ∀ p ∈ P.ribbons, p.framed.proj ∈ columnBox b c → ∃ j, ∃ w ∈ Icc b c,
      ∃ r : ℝ, 0 < r ∧ p = (⟨!₂[y j, w, 0], W j w⟩,
        ⟨!₂[y j, w, 0], r • !₂[0, rowSign (l.get j), 0]⟩, (l.get j).1) := by
    intro p hp hpc
    obtain ⟨j, h0, h2, -, ⟨hcl, hs⟩, hd0, hd2⟩ := hrow.straight p hp hpc
    have hz : p.framed.proj = !₂[y j, p.framed.proj 1, 0] := by
      ext k; fin_cases k
      exacts [h0.trans (by simp), by simp, h2.trans (by simp)]
    refine ⟨j, _, hpc.2.2, rowSign (l.get j) * coord 1 p.direction, ?_,
      Prod.ext (Bundle.TotalSpace.ext hz (heq_of_eq (hW j _ hpc.2.2 p hp hz)))
        (Prod.ext (Bundle.TotalSpace.ext ((hpin p hp).trans hz) (heq_of_eq ?_)) hcl)⟩
    · revert hs
      generalize l.get j = k
      rcases k with ⟨_, _ | _⟩ <;> simp [rowSign]
    have hv : ∀ v : Space, v 0 = 0 → v 2 = 0 →
        v = (rowSign (l.get j) * v 1) • !₂[0, rowSign (l.get j), 0] := fun v h0 h2 => by
      ext k
      fin_cases k
      · simpa using h0
      · simp
        linear_combination -(v 1) * rowSign_mul_self (l.get j)
      · simpa using h2
    exact hv p.direction.2 hd0 hd2
  constructor
  · intro hqG
    obtain ⟨p, hp, rfl⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).subset
      (show q ∈ _ from ⟨hqG, image_mono hcol hq⟩)
    obtain ⟨j, w, hw, r, hr, rfl⟩ := hform p hp (hinj.mem_set_image.1 hq)
    exact ⟨j, w, hw, r, hr, rfl⟩
  · rintro ⟨j, w, hw, r, hr, rfl⟩
    obtain ⟨p, hp, hpz⟩ := hrow.covered j w hw
    have hpc : p.framed.proj ∈ columnBox b c :=
      (show p.framed.proj = _ from hpz) ▸ hrow.mem_columnBox j hw
    obtain ⟨i, v, -, r₀, hr₀, rfl⟩ := hform p hp hpc
    have e0 : y i = y j := by
      simpa [RibbonPoint.framed] using congrArg (fun z : Space => z 0) hpz
    have e1 : v = w := by simpa [RibbonPoint.framed] using congrArg (fun z : Space => z 1) hpz
    obtain rfl := hrow.strictMono.injective e0
    subst e1
    obtain ⟨⟨e, u, hu, q₀, hq₀, he⟩, -⟩ :=
      (congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset (mem_image_of_mem _ hp)
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have h2' : (tangentMap (𝓡 3) I φ ⟨!₂[y i, v, 0],
        r₀ • !₂[0, rowSign (l.get i), 0]⟩).2 = (q₀ • G.velocity e u : E) :=
      congrArg (fun v : TangentBundle I M => (v.2 : E)) h2
    have h2'' : tangentMap (𝓡 3) I φ ⟨!₂[y i, v, 0], r₀ • !₂[0, rowSign (l.get i), 0]⟩ =
        ⟨G.curve e u, q₀ • G.velocity e u⟩ := h2
    refine ⟨e, u, hu, r * q₀ / r₀, by positivity,
      Prod.ext h1 (Prod.ext (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)) h3)⟩
    · exact (congrArg (fun v : TangentBundle I M => v.proj) h2'' :)
    refine (?_ : ((mfderiv (𝓡 3) I φ !₂[y i, v, 0]) (r • !₂[0, rowSign (l.get i), 0]) : E) =
      (r * q₀ / r₀) • (G.velocity e u : E))
    have hlin := (mfderiv (𝓡 3) I φ !₂[y i, v, 0]).map_smul (r / r₀)
      (r₀ • !₂[0, rowSign (l.get i), 0])
    rw [show (r • !₂[0, rowSign (l.get i), 0] : Space) =
      (r / r₀) • r₀ • !₂[0, rowSign (l.get i), 0] by
        rw [smul_smul, div_mul_cancel₀ _ hr₀.ne']]
    refine hlin.trans ((congrArg (fun v : E => (r / r₀) • v) h2').trans ?_)
    show (r / r₀) • q₀ • (G.velocity e u : E) = _
    rw [smul_smul, div_mul_eq_mul_div]

end ShowsInCube

/-- **A shown diagram can be replaced by what a tangle shows**, changing the graph in the cube
alone, when the tangle has the places and the framings of the rows and its free ends on the outer
faces of the rows. -/
theorem ShowsInCube.exists_replace_of_tangle [T2Space M] {φ : Space → M}
    {G : EmbeddedRibbonGraph κ Coupon I M} {d d' : SlicedTangle κ Coupon s t} {δ : ℝ}
    {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {P : SpacePicture κ Coupon}
    (h : ShowsInCube φ G d δ x x' P) (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ)
    (hend : ∀ i k m, G.endpoint (i, k) = Sum.inr m →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' columnBox (-(1 + δ)) (1 + δ))
    {W : Fin s.length → ℝ → Space} (hWP : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ P.ribbons,
      p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w)
    {W' : Fin t.length → ℝ → Space} (hWP' : ∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ P.ribbons,
      p.framed.proj = !₂[x' j, w, 0] → p.framed.2 = W' j w)
    {S₀ : RibbonTangle.Tangle κ Coupon}
    (hS₀ : ShowsInCube id S₀ d' δ x x' (RibbonPicture.ofGraph S₀))
    (hS₀e : ∀ i b k, S₀.endpoint (i, b) = Sum.inr k →
      |(S₀.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + δ)
    (hSW : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ (RibbonPicture.ofGraph S₀).ribbons,
      p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w)
    (hSW' : ∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ (RibbonPicture.ofGraph S₀).ribbons,
      p.framed.proj = !₂[x' j, w, 0] → p.framed.2 = W' j w) :
    ∃ G' : EmbeddedRibbonGraph κ Coupon I M,
      ShowsInCube φ G' d' δ x x' (RibbonPicture.ofGraph S₀) ∧
      (RibbonPicture.ofGraph G').restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph G).restrict (φ '' closedBox)ᶜ ∧
      ∀ i k m, G'.endpoint (i, k) = Sum.inr m → ∃ i' k' m',
        G.endpoint (i', k') = Sum.inr m' ∧
          G'.curve (Sum.inr i) ((k : ℕ) : ℝ) = G.curve (Sum.inr i') ((k' : ℕ) : ℝ) := by
  have hinj := hφ.1.injective
  have himm : ∀ z, Injective (mfderiv (𝓡 3) I φ z) := fun z => (hφ.bijective_mfderiv z).1
  set S := S₀.map hφ.2.1 hinj himm
  have hSmap : RibbonPicture.ofGraph S =
      ((RibbonPicture.ofGraph S₀).map φ : RibbonPicture κ Coupon I M) :=
    S₀.ofGraph_map hφ.2.1 hinj himm
  have hS : ShowsInCube φ S d' δ x x' (RibbonPicture.ofGraph S₀) :=
    hS₀.map (Q := (∅, ∅)) mdifferentiable_id hinj (hφ.2.1.mdifferentiable (by simp))
      (hSmap.trans (Prod.ext (union_empty _).symm (union_empty _).symm))
      (by simp [RibbonPicture.points, RibbonPicture.ribbonSet, RibbonPicture.ribbons,
        RibbonPicture.coupons])
  set C := columnBox (-(1 + δ)) (1 + δ)
  set c := 1 + δ / 2 with hcdef
  set U₀ : Set Space := {z | |z 0| < 1 ∧ |z 1| < c ∧ |z 2| < 1}
  set U := φ '' U₀
  have hU₀ : IsOpen U₀ := by
    simp only [U₀, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hU : IsOpen U := hφ.1.isOpenMap _ hU₀
  classical
  set X : Finset M := Finset.univ.image (fun j => φ !₂[x j, -c, 0]) ∪
    Finset.univ.image fun j => φ !₂[x' j, c, 0]
  have hXmem : ∀ p ∈ (X : Set M), ∃ z, φ z = p ∧
      ((∃ j, z = !₂[x j, -c, 0]) ∨ ∃ j, z = !₂[x' j, c, 0]) := fun p hp => by
    simp only [X, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ, mem_union,
      mem_range] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
    exacts [⟨_, rfl, .inl ⟨j, rfl⟩⟩, ⟨_, rfl, .inr ⟨j, rfl⟩⟩]
  have hX1 : ∀ z : Space, φ z ∈ (X : Set M) → |z 1| = c ∧ |z 0| < 1 ∧ z 2 = 0 := fun z hz => by
    obtain ⟨z', hz', ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ := hXmem _ hz <;> obtain rfl := hinj hz'
    · exact ⟨by simp [abs_of_pos (show 0 < c by simp [c]; linarith)],
        by simpa using h.below.abs_lt j, by simp⟩
    · exact ⟨by simp [abs_of_pos (show 0 < c by simp [c]; linarith)],
        by simpa using h.above.abs_lt j, by simp⟩
  have hXU : Disjoint (X : Set M) U := disjoint_left.2 fun p hp ⟨z, hz, hzp⟩ =>
    hz.2.1.ne (hX1 z (hzp ▸ hp)).1
  have hUC : U₀ ⊆ C := fun z hz => ⟨hz.1.le, hz.2.2.le, by
    constructor <;> linarith [(abs_lt.1 hz.2.1).1, (abs_lt.1 hz.2.1).2]⟩
  have hclose : ∀ {d₁ : SlicedTangle κ Coupon s t} {T : EmbeddedRibbonGraph κ Coupon I M}
      {Q : SpacePicture κ Coupon}, ShowsInCube φ T d₁ δ x x' Q →
      closure ((RibbonPicture.ofGraph T).ribbonSet ∩ U) ∩ (RibbonPicture.ofGraph T).ribbonSet ⊆
        U ∪ (X : Set M) := by
    intro d₁ T Q hT p ⟨hp, hpT⟩
    have hK : IsClosed (φ '' columnBox (-c) c) :=
      ((isCompact_columnBox _ _).image hφ.1.continuous).isClosed
    obtain ⟨z, hz, rfl⟩ := closure_minimal (inter_subset_right.trans (image_mono fun z hz =>
      (⟨hz.1.le, hz.2.2.le, abs_le.1 hz.2.1.le⟩ : z ∈ columnBox (-c) c))) hK hp
    have hzC : z ∈ C := columnBox_subset (by linarith) (by linarith) hz
    rcases lt_or_eq_of_le (abs_le.2 hz.2.2) with hlt | heq
    · refine .inl (mem_image_of_mem φ ?_)
      rcases hT.ribbonSet_cases hφ hzC hpT with ⟨h0, -, h2⟩ | ⟨-, j, hj⟩ | ⟨-, j, hj⟩
      · exact ⟨h0, hlt, h2⟩
      · exact ⟨by rw [hj]; simpa using h.below.abs_lt j, hlt, by rw [hj]; simp⟩
      · exact ⟨by rw [hj]; simpa using h.above.abs_lt j, hlt, by rw [hj]; simp⟩
    · refine .inr ?_
      simp only [X, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ, mem_union,
        mem_range]
      rcases hT.ribbonSet_cases hφ hzC hpT with ⟨-, h1, -⟩ | ⟨hm, j, hj⟩ | ⟨hm, j, hj⟩
      · linarith
      · refine .inl ⟨j, congrArg φ ?_⟩
        rw [abs_of_nonpos (by linarith [hm.2.2.2])] at heq
        rw [hj, show z 1 = -c by linarith]
      · refine .inr ⟨j, congrArg φ ?_⟩
        rw [abs_of_nonneg (by linarith [hm.2.2.1])] at heq
        rw [hj, heq]
  have hcpn : ∀ {d₁ : SlicedTangle κ Coupon s t} {T : EmbeddedRibbonGraph κ Coupon I M}
      {Q : SpacePicture κ Coupon}, ShowsInCube φ T d₁ δ x x' Q → ∀ i,
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon i p ∈ U ∧ T.coupon i p ∈ φ '' closedBox) ∨
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon i p ∉ φ '' C := by
    intro d₁ T Q hT i
    rcases hT.coupon_side hinj i with hd | hd
    · exact .inr fun p hp hm => disjoint_left.1 hd (mem_image_of_mem _ hp) hm
    refine .inl fun p hp => ⟨?_, hd (mem_image_of_mem _ hp)⟩
    obtain ⟨c', hc', e'⟩ := (congrArg RibbonPicture.coupons hT.restrict_eq).subset
      (show ((fun q : Icc (0 : ℝ × ℝ) 1 => T.coupon i q), T.label i) ∈ _ from
        ⟨⟨i, rfl⟩, ⟨p, hp⟩, image_mono (closedBox_subset_columnBox hδ.le)
          (hd (mem_image_of_mem _ hp))⟩)
    obtain ⟨h0, h1, h2⟩ := hT.coupon_mem hinj hc' ⟨p, hp⟩
    exact ⟨c'.1 ⟨p, hp⟩, ⟨h0, h1.trans_lt (by simp [c]; linarith), h2⟩,
      congrFun (congrArg Prod.fst e') ⟨p, hp⟩⟩
  have hXC : ∀ p ∈ (X : Set M), p ∈ φ '' C := fun p hp => by
    obtain ⟨z, rfl, -⟩ := hXmem p hp
    obtain ⟨h1, h0, h2⟩ := hX1 z hp
    exact mem_image_of_mem φ ⟨h0.le, by simp [h2],
      abs_le.1 (h1.le.trans (by simp [c]; linarith))⟩
  -- on the rows both graphs show the same
  have hrows : ∀ q : RibbonPoint κ I M,
      q.framed.proj ∈ φ '' columnBox (-(1 + δ)) (-1) ∪ φ '' columnBox 1 (1 + δ) →
      (q ∈ (RibbonPicture.ofGraph G).ribbons ↔ q ∈ (RibbonPicture.ofGraph S).ribbons) := by
    rintro q (hq | hq)
    · rw [h.mem_ribbons_row_iff hφ h.below le_rfl (by linarith) hWP hq,
        hS.mem_ribbons_row_iff hφ hS.below le_rfl (by linarith) hSW hq]
    · rw [h.mem_ribbons_row_iff hφ h.above (by linarith) le_rfl hWP' hq,
        hS.mem_ribbons_row_iff hφ hS.above (by linarith) le_rfl hSW' hq]
  set F : Set M := {p | ∃ i k m, G.endpoint (i, k) = Sum.inr m ∧
    p = G.curve (Sum.inr i) ((k : ℕ) : ℝ)}
  have hFC : ∀ p ∈ F, p ∉ φ '' C := by
    rintro p ⟨i, k, m, he, rfl⟩
    exact hend i k m he
  have hSe : ∀ i k m, S.endpoint (i, k) = Sum.inr m →
      (S.edge i ((k : ℕ) : ℝ)).proj ∉ U ∪ (X : Set M) := by
    intro i k m he
    have h1 := hS₀e i k m he
    show φ (S₀.edge i ((k : ℕ) : ℝ)).proj ∉ _
    rintro (hm | hm)
    · have := (hinj.mem_set_image.1 hm).2.1
      rw [h1] at this
      simp [c] at this
      linarith
    · have := (hX1 _ hm).1
      rw [h1] at this
      simp [c] at this
      linarith
  obtain ⟨G', hG', hfree⟩ := RibbonPicture.exists_glue_graph G S hU X hXU (hclose h) (hclose hS)
    (fun i => (hcpn h i).imp (fun hi p hp => (hi p hp).1) fun hi p hp hm =>
      hi p hp (hm.elim (fun hm => image_mono hUC hm) (hXC _)))
    (fun i => (hcpn hS i).imp (fun hi p hp => (hi p hp).1) fun hi p hp hm =>
      hi p hp (hm.elim (fun hm => image_mono hUC hm) (hXC _)))
    (fun i k m he hm => hend i k m he (hXC _ hm))
    (fun i k m he hm => hSe i k m he (.inr hm))
    (fun p hp => by
      obtain ⟨z, rfl, -⟩ := hXmem p hp
      obtain ⟨h1, h0, h2⟩ := hX1 z hp
      refine ⟨φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ 1 < |z 1| ∧ |z 1| < 1 + δ},
        hφ.1.isOpenMap _ ?_, mem_image_of_mem φ ⟨h0, by simp [h2], by
          rw [h1]; simp [c]; linarith, by rw [h1]; simp [c]; linarith⟩, fun q hq => hrows q ?_⟩
      · simp only [ofPred_and]
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              (isOpen_lt (by fun_prop) continuous_const)))
      obtain ⟨w, ⟨w0, w2, w1, w1'⟩, hw⟩ := hq
      rw [← hw]
      rcases lt_abs.1 w1 with hp | hp
      · exact .inr (mem_image_of_mem φ ⟨w0.le, w2.le, hp.le, (abs_lt.1 w1').2.le⟩)
      · exact .inl (mem_image_of_mem φ ⟨w0.le, w2.le, (abs_lt.1 w1').1.le, by linarith⟩))
    (R := Fᶜ) (fun i k m he hm => hm.1 ⟨i, k, m, he, rfl⟩)
    (fun i k m he hm => hSe i k m he hm.2)
  refine ⟨G', ⟨?_, hS.isDrawing, hS.below, hS.above⟩, ?_,
    fun i k m he => not_not.1 (hfree i k m he)⟩
  · rw [← hS.restrict_eq, hG']
    refine Prod.ext (Set.ext fun q => ⟨?_, ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
    · rintro ⟨⟨hq, hn⟩ | ⟨hq, -⟩, hC⟩
      · refine ⟨(hrows q ?_).1 hq, hC⟩
        obtain ⟨z, hz, hzq⟩ := hC
        rw [← hzq]
        rcases h.ribbonSet_cases hφ hz ⟨q, hq, hzq.symm⟩ with ⟨h0, h1, h2⟩ | hr | hr
        · exact absurd (hzq ▸ mem_image_of_mem φ
            (⟨h0, h1.trans_lt (by simp [c]; linarith), h2⟩ : z ∈ U₀)) hn
        exacts [.inl (mem_image_of_mem φ hr.1), .inr (mem_image_of_mem φ hr.1)]
      · exact ⟨hq, hC⟩
    · rintro ⟨hq, hC⟩
      by_cases hm : q.framed.proj ∈ U
      · exact ⟨.inr ⟨hq, hm⟩, hC⟩
      refine ⟨.inl ⟨(hrows q ?_).2 hq, hm⟩, hC⟩
      obtain ⟨z, hz, hzq⟩ := hC
      rw [← hzq]
      rcases hS.ribbonSet_cases hφ hz ⟨q, hq, hzq.symm⟩ with ⟨h0, h1, h2⟩ | hr | hr
      · exact absurd (hzq ▸ mem_image_of_mem φ
          (⟨h0, h1.trans_lt (by simp [c]; linarith), h2⟩ : z ∈ U₀)) hm
      exacts [.inl (mem_image_of_mem φ hr.1), .inr (mem_image_of_mem φ hr.1)]
    · rintro ⟨⟨⟨i, rfl⟩, p, hp⟩ | ⟨hq, -⟩, hC⟩
      · obtain ⟨w, hw⟩ := hC
        rcases hcpn h i with hi | hi
        · exact absurd (hi p p.2).1 hp
        · exact absurd hw (hi w w.2)
      · exact ⟨hq, hC⟩
    · rintro ⟨⟨i, rfl⟩, w, hw⟩
      rcases hcpn hS i with hi | hi
      · exact ⟨.inr ⟨⟨i, rfl⟩, w, (hi w w.2).1⟩, w, hw⟩
      · exact absurd hw (hi w w.2)
  rw [hG']
  have hmidrow : ∀ {d₁ : SlicedTangle κ Coupon s t} {T : EmbeddedRibbonGraph κ Coupon I M}
      {Q : SpacePicture κ Coupon}, ShowsInCube φ T d₁ δ x x' Q → ∀ q : RibbonPoint κ I M,
      q ∈ (RibbonPicture.ofGraph T).ribbons → q.framed.proj ∈ U →
      q.framed.proj ∉ φ '' closedBox →
      q.framed.proj ∈ φ '' columnBox (-(1 + δ)) (-1) ∪ φ '' columnBox 1 (1 + δ) := by
    rintro d₁ T Q hT q hq ⟨z, hz, hzq⟩ hn
    rw [← hzq] at hn ⊢
    rcases mem_closedBox_or_of_mem_columnBox (hUC hz) with hm | hm | hm
    exacts [absurd (mem_image_of_mem φ hm) hn, .inl (mem_image_of_mem φ hm),
      .inr (mem_image_of_mem φ hm)]
  refine Prod.ext (Set.ext fun q => ⟨?_, ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨⟨hq, -⟩ | ⟨hq, hm⟩, hn⟩
    exacts [⟨hq, hn⟩, ⟨(hrows q (hmidrow hS q hq hm hn)).2 hq, hn⟩]
  · rintro ⟨hq, hn⟩
    by_cases hm : q.framed.proj ∈ U
    exacts [⟨.inr ⟨(hrows q (hmidrow h q hq hm hn)).1 hq, hm⟩, hn⟩, ⟨.inl ⟨hq, hm⟩, hn⟩]
  · rintro ⟨⟨hq, -⟩ | ⟨⟨i, rfl⟩, p, hp⟩, w, hw⟩
    · exact ⟨hq, w, hw⟩
    · rcases hcpn hS i with hi | hi
      · exact absurd (hi w w.2).2 hw
      · exact absurd (image_mono hUC hp) (hi p p.2)
  · rintro ⟨⟨i, rfl⟩, w, hw⟩
    refine ⟨.inl ⟨⟨i, rfl⟩, w, fun hm => ?_⟩, w, hw⟩
    rcases hcpn h i with hi | hi
    · exact hw (hi w w.2).2
    · exact hi w w.2 (image_mono hUC hm)

/-- **A shown diagram can be replaced by any diagram with the same ends**, changing the graph in
the cube alone. -/
theorem ShowsInCube.exists_replace [T2Space M] {φ : Space → M}
    {G : EmbeddedRibbonGraph κ Coupon I M} {d : SlicedTangle κ Coupon s t} {δ : ℝ}
    {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {P : SpacePicture κ Coupon}
    (h : ShowsInCube φ G d δ x x' P) (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ)
    (hend : ∀ i k m, G.endpoint (i, k) = Sum.inr m →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' columnBox (-(1 + δ)) (1 + δ))
    (d' : SlicedTangle κ Coupon s t) :
    ∃ (G' : EmbeddedRibbonGraph κ Coupon I M) (P' : SpacePicture κ Coupon),
      ShowsInCube φ G' d' δ x x' P' ∧
      (RibbonPicture.ofGraph G').restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph G).restrict (φ '' closedBox)ᶜ ∧
      ∀ i k m, G'.endpoint (i, k) = Sum.inr m → ∃ i' k' m',
        G.endpoint (i', k') = Sum.inr m' ∧
          G'.curve (Sum.inr i) ((k : ℕ) : ℝ) = G.curve (Sum.inr i') ((k' : ℕ) : ℝ) := by
  obtain ⟨W, hW, hW2, hW0, hWP⟩ :=
    h.below.exists_framing hφ h.restrict_eq (columnBox_subset le_rfl (by linarith)) hend
      (by linarith)
  obtain ⟨W', hW', hW2', hW0', hWP'⟩ :=
    h.above.exists_framing hφ h.restrict_eq (columnBox_subset (by linarith) le_rfl) hend
      (by linarith)
  obtain ⟨S₀, hS₀, hbox, hS₀e, hSW, hSW', -⟩ := exists_framed_realisation d' hδ h.below.strictMono
    h.below.abs_lt h.above.strictMono h.above.abs_lt W hW hW2 hW0 W' hW' hW2' hW0'
  obtain ⟨G', hG', hoff, hfree⟩ :=
    h.exists_replace_of_tangle hφ hδ hend hWP hWP' hS₀ hS₀e hSW hSW'
  exact ⟨G', _, hG', hoff, hfree⟩

end Canon.Skein

end
