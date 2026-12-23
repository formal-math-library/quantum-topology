/-
The prisms between the two pushes of a block to the derived subdivision.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Prism
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChainCarriers
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.BlockBases

/-!
# Pushes of blocks

A point of a block is pushed to the centres of the least and of the largest face of its chain.  For
a cocycle supported near a full polyhedron the prism between the pushes is closed off the
polyhedron in the block of a vertex or an edge, and on the cell of a triangle there it is the
value round the triangle up to a difference.

## Main definitions and results

* `ShadowSignature.pushLow`, `ShadowSignature.pushUp`: the pushes.
* `ShadowSignature.isClosedOn_push`: the prism is closed.
* `ShadowSignature.prism_push_eq`: it on the cell of a triangle.
* `ShadowSignature.junctionPotential_sub`: the differences at a flag.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {X : Set E}

/-- The centre of the least face of the chain of a point. -/
def pushLow (K : SimplicialComplex ℝ E) (c : Finset E → E) (x : E) : E :=
  c (lowFace K c x)

/-- The centre of the largest face of the chain of a point. -/
def pushUp (K : SimplicialComplex ℝ E) (c : Finset E → E) (x : E) : E :=
  c (upFace K c x)

/-- The part of the prism on the cell of `τ` and `σ` that is a difference. -/
def junctionPotential (K : SimplicialComplex ℝ E) (c : Finset E → E) (φ : (Fin 3 → E) → ℝ)
    (τ σ : Finset E) (x : E) : ℝ :=
  φ ![pushLow K c x, c σ, pushUp K c x] - φ ![c τ, pushLow K c x, c σ]

variable {hc : IsCentreMap K c} (hc₁ : IsCentreMap (derived K c hc) c₁)

include hc₁ in
/-- A point of the cell of a chain is in the complex, and the chain is in that of the point. -/
theorem mem_space_of_dualCell {C₀ : Finset (Finset E)} (hC₀ : ∀ t ∈ C₀, t ∈ K.faces) {x : E}
    (hx : x ∈ dualCell (derived K c hc) c₁ (C₀.image c)) :
    x ∈ K.space ∧ C₀ ⊆ chainAt K c x := by
  refine ⟨?_, fun t ht => mem_chainAt_of_dualCell hc hc₁ (hC₀ t ht) (dualCell_anti
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem c ht)) hx)⟩
  rw [dualCell_eq_chainSet] at hx
  exact (isSubdivision_derived hc).space_eq ▸ chainSet_subset_space hc₁ hx

/-- A point in a simplex of centres has its chain among them. -/
theorem exists_chain_of_mem_hull {d : Finset E} (hd : d ∈ (derived K c hc).faces) :
    ∃ C, IsFaceChain K C ∧ C.image c = d ∧
      ∀ x ∈ convexHull ℝ (d : Set E), x ∈ K.space ∧ chainAt K c x ⊆ C := by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hd
  refine ⟨C, hC, rfl, fun x hx => ?_⟩
  have hxK : x ∈ K.space :=
    (isSubdivision_derived hc).space_eq ▸ (derived K c hc).convexHull_subset_space hd hx
  exact ⟨hxK, chainAt_subset hc hxK hC hx⟩

/-- The pushes of a point stay in every simplex through it. -/
theorem push_mem {d : Finset E} (hd : d ∈ (derived K c hc).faces) {x : E}
    (hx : x ∈ convexHull ℝ (d : Set E)) : pushLow K c x ∈ d ∧ pushUp K c x ∈ d := by
  obtain ⟨C, -, rfl, hC⟩ := exists_chain_of_mem_hull hd
  obtain ⟨hxK, hsub⟩ := hC x hx
  exact ⟨Finset.mem_image_of_mem c (hsub (lowFace_mem hc hxK).1),
    Finset.mem_image_of_mem c (hsub (upFace_mem hc hxK).1)⟩

section Cells

variable {τ : Finset E} {x : E} (hτ : τ ∈ K.faces)
  (hx : x ∈ dualCell (derived K c hc) c₁ {c τ})
include hc₁ hτ hx

/-- In the block of a face the least face lies in it. -/
theorem lowFace_subset : lowFace K c x ⊆ τ := by
  have h := mem_space_of_dualCell hc₁ (C₀ := {τ}) (by simpa using hτ) (by simpa using hx)
  exact (lowFace_mem hc h.1).2 τ (h.2 (Finset.mem_singleton_self τ))

/-- In the block of a face the largest face contains it, strictly when the face is in the
polyhedron and the point is not. -/
theorem pushUp_mem_offCentres (hfull : fullSet K X = X) (hτX : ↑τ ⊆ X) (hxX : x ∉ X) :
    pushUp K c x ∈ offCentres K c X τ := by
  have h := mem_space_of_dualCell hc₁ (C₀ := {τ}) (by simpa using hτ) (by simpa using hx)
  have hnot := upFace_not_subset hc hfull h.1 hxX
  exact ⟨upFace K c x, ⟨(chainAt_spec hc h.1).1.1 _ (upFace_mem hc h.1).1,
    ((upFace_mem hc h.1).2 τ (h.2 (Finset.mem_singleton_self τ))).ssubset_of_ne
      fun e => hnot (e ▸ hτX), hnot⟩, rfl⟩

end Cells

omit [DecidableEq E] in
/-- Centres beyond a face outside the polyhedron are not among those in it. -/
theorem notMem_centresIn_of_offCentres (hc : IsCentreMap K c) {r : Finset E} {x : E}
    (hx : x ∈ offCentres K c X r) : x ∉ centresIn K c X := by
  obtain ⟨t, ⟨ht, -, htX⟩, rfl⟩ := hx
  exact fun h => htX ((centre_mem_centresIn hc ht).1 h)

variable {L : SimplicialComplex ℝ E} {φ : (Fin 3 → E) → ℝ}
  (hφ : φ ∈ cocycles (derived K c hc) L 2)
include hφ

/-- The cocycle vanishes at three centres of faces in one edge. -/
theorem apply_eq_zero_of_subset {C : Finset (Finset E)} (hC : IsFaceChain K C) {τ : Finset E}
    (hτ2 : τ.card ≤ 2) {t : Fin 3 → Finset E} (htC : ∀ i, t i ∈ C) (ht : ∀ i, t i ⊆ τ) :
    φ ![c (t 0), c (t 1), c (t 2)] = 0 := by
  refine hφ.1.1.eq_zero fun hi => ?_
  have key : ∀ i j, (t i).card = (t j).card → t i = t j := fun i j h =>
    (hC.2 _ (htC i) _ (htC j)).elim (fun hs => Finset.eq_of_subset_of_card_le hs h.ge)
      fun hs => (Finset.eq_of_subset_of_card_le hs h.le).symm
  have hb : ∀ i, 1 ≤ (t i).card ∧ (t i).card ≤ 2 := fun i =>
    ⟨(K.nonempty_of_mem_faces (hC.1 _ (htC i))).card_pos, (Finset.card_le_card (ht i)).trans hτ2⟩
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ (t i).card = (t j).card := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => (⟨(t i).card - 1, by have := hb i; omega⟩ : Fin 2)) (by simp)
    exact ⟨i, j, hij, by
      have := Fin.mk.inj h
      have := hb i
      have := hb j
      omega⟩
  refine hij (hi ?_)
  have e : ∀ k, ![c (t 0), c (t 1), c (t 2)] k = c (t k) := fun k => by fin_cases k <;> rfl
  rw [e, e, key i j h]

variable (hsupp : ∀ u, (∀ i, u i ∉ centresIn K c X) → φ u = 0)
include hsupp

/-- **Round a triangle the cocycle is closed.** -/
theorem isClosedOn_round {σ : Finset E} (hσ : σ ∈ K.faces) :
    IsClosedOn (derived K c hc) (offCentres K c X σ) fun x y => φ ![c σ, x, y] := by
  intro s hs hsV x hx y hy z hz
  have ht := union_mem_derived (X := X) (r := σ) (C₀ := {σ})
    ⟨fun t ht => by rwa [Finset.mem_singleton.1 ht], fun t ht u hu =>
      .inl (by rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 hu])⟩
    (fun t ht => (Finset.mem_singleton.1 ht).subset) hs hsV
  have h := cocycle_eq hφ ht (Finset.mem_union_left s (Finset.mem_image_of_mem c
    (Finset.mem_singleton_self σ))) (Finset.mem_union_right _ hx)
    (Finset.mem_union_right _ hy) (Finset.mem_union_right _ hz)
  have h0 : φ ![x, y, z] = 0 := hsupp _ fun i => notMem_centresIn_of_offCentres hc
    (r := σ) (by fin_cases i <;> [exact hsV hx; exact hsV hy; exact hsV hz])
  beta_reduce
  linarith

include hc₁

/-- **The prism between the pushes is closed in a block off the polyhedron.** -/
theorem isClosedOn_push (hfull : fullSet K X = X) {τ : Finset E} (hτ : τ ∈ K.faces)
    (hτX : ↑τ ⊆ X) (hτ2 : τ.card ≤ 2) {M : SimplicialComplex ℝ E} {V : Set E} {g : E → E}
    (hgV : ∀ x ∈ V, g x ∈ dualCell (derived K c hc) c₁ {c τ} \ X)
    (hg : ∀ s ∈ M.faces, ↑s ⊆ V →
      ∃ d ∈ (derived K c hc).faces, g '' (s : Set E) ⊆ convexHull ℝ (d : Set E)) :
    IsClosedOn M V fun p q => prism φ (pushLow K c) (pushUp K c) (g p) (g q) := by
  refine isClosedOn_prism hφ (f := pushLow K c ∘ g) (g := pushUp K c ∘ g) (fun s hs hsV => ?_)
    (fun s hs hsV x hx y hy z hz => ?_) fun s hs hsV x hx y hy z hz => hsupp _ fun i =>
      notMem_centresIn_of_offCentres hc (r := τ) (by
        have h : ∀ u ∈ s, pushUp K c (g u) ∈ offCentres K c X τ := fun u hu =>
          pushUp_mem_offCentres hc₁ hτ (hgV u (hsV hu)).1 hfull hτX (hgV u (hsV hu)).2
        fin_cases i <;> [exact h x hx; exact h y hy; exact h z hz])
  · obtain ⟨d, hd, hgd⟩ := hg s hs hsV
    refine ⟨d, hd, Finset.union_subset ?_ ?_⟩ <;> refine Finset.image_subset_iff.2 fun u hu => ?_
    · exact (push_mem hd (hgd (mem_image_of_mem g hu))).1
    · exact (push_mem hd (hgd (mem_image_of_mem g hu))).2
  · obtain ⟨d, hd, hgd⟩ := hg s hs hsV
    obtain ⟨C, hC, -, hCx⟩ := exists_chain_of_mem_hull hd
    have h : ∀ u ∈ s, lowFace K c (g u) ∈ C ∧ lowFace K c (g u) ⊆ τ := fun u hu =>
      ⟨(hCx _ (hgd (mem_image_of_mem g hu))).2
        (lowFace_mem hc (hCx _ (hgd (mem_image_of_mem g hu))).1).1,
        lowFace_subset hc₁ hτ (hgV u (hsV hu)).1⟩
    exact apply_eq_zero_of_subset hφ hC hτ2
      (t := ![lowFace K c (g x), lowFace K c (g y), lowFace K c (g z)])
      (fun i => by fin_cases i <;> [exact (h x hx).1; exact (h y hy).1; exact (h z hz).1])
      (fun i => by fin_cases i <;> [exact (h x hx).2; exact (h y hy).2; exact (h z hz).2])

omit hsupp in
/-- **The prism on the cell of a triangle.** -/
theorem prism_push_eq {τ σ : Finset E} (hτ : τ ∈ K.faces) (hτ2 : τ.card ≤ 2) (hσ : σ ∈ K.faces)
    {p q : E} {d : Finset E} (hd : d ∈ (derived K c hc).faces)
    (hp : p ∈ convexHull ℝ (d : Set E)) (hq : q ∈ convexHull ℝ (d : Set E))
    (hpJ : p ∈ dualCell (derived K c hc) c₁ {c τ, c σ})
    (hqJ : q ∈ dualCell (derived K c hc) c₁ {c τ, c σ}) :
    prism φ (pushLow K c) (pushUp K c) p q = φ ![c σ, pushUp K c p, pushUp K c q] +
      (junctionPotential K c φ τ σ q - junctionPotential K c φ τ σ p) := by
  obtain ⟨C, hC, rfl, hCx⟩ := exists_chain_of_mem_hull hd
  have hmem : ∀ {x}, x ∈ dualCell (derived K c hc) c₁ {c τ, c σ} →
      x ∈ K.space ∧ ({τ, σ} : Finset (Finset E)) ⊆ chainAt K c x := fun hx =>
    mem_space_of_dualCell hc₁ (by simp [hτ, hσ]) (by simpa using hx)
  have hsubC := (hmem hpJ).2.trans (hCx p hp).2
  have hs : c σ ∈ C.image c := Finset.mem_image_of_mem c (hsubC (by simp))
  have htC : c τ ∈ C.image c := Finset.mem_image_of_mem c (hsubC (by simp))
  obtain ⟨hPp, hQp⟩ := push_mem hd hp
  obtain ⟨hPq, hQq⟩ := push_mem hd hq
  have h₁ := prism_eq_add hφ hd hs hPp hPq hQp hQq
  have h₂ := cocycle_eq hφ hd htC hPp hPq hs
  have h₃ : φ ![c τ, pushLow K c p, pushLow K c q] = 0 :=
    apply_eq_zero_of_subset hφ hC hτ2 (t := ![τ, lowFace K c p, lowFace K c q])
      (fun i => by
        fin_cases i <;> [exact hsubC (by simp); exact (hCx p hp).2 (lowFace_mem hc (hCx p hp).1).1;
          exact (hCx q hq).2 (lowFace_mem hc (hCx q hq).1).1])
      fun i => by
        fin_cases i <;> [exact subset_rfl;
          exact (lowFace_mem hc (hmem hpJ).1).2 τ ((hmem hpJ).2 (by simp));
          exact (lowFace_mem hc (hmem hqJ).1).2 τ ((hmem hqJ).2 (by simp))]
  rw [h₁, junctionPotential, junctionPotential]
  linarith

omit hsupp in
/-- **The differences at a flag of a triangle.** -/
theorem junctionPotential_sub {v : E} {e σ : Finset E} (hv : {v} ∈ K.faces) {x : E}
    (hx : x ∈ dualCell (derived K c hc) c₁ {c {v}}) :
    junctionPotential K c φ e σ x - junctionPotential K c φ {v} σ x = φ ![c {v}, c e, c σ] := by
  have hlow : pushLow K c x = c {v} := by
    have hK := (mem_space_of_dualCell hc₁ (C₀ := {{v}}) (by simpa using hv)
      (by simpa using hx)).1
    rw [pushLow, (Finset.subset_singleton_iff.1 (lowFace_subset hc₁ hv hx)).resolve_left
      (K.nonempty_of_mem_faces ((chainAt_spec hc hK).1.1 _ (lowFace_mem hc hK).1)).ne_empty]
  have h₀ : φ ![c {v}, c {v}, c σ] = 0 :=
    hφ.1.1.eq_zero fun hi => absurd (@hi 0 1 rfl) (by decide)
  have h₁ : φ ![c e, c {v}, c σ] = -φ ![c {v}, c e, c σ] := by
    rw [show (![c e, c {v}, c σ] : Fin 3 → E) =
      ![c {v}, c e, c σ] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) by funext i; fin_cases i <;> rfl,
      hφ.1.1, Equiv.Perm.sign_swap (by decide)]
    simp
  rw [junctionPotential, junctionPotential, hlow, h₀, h₁]
  ring

end ShadowSignature
