/-
Linked triangulations given by barycentric weights.
-/
import Canon.Lemmas.SpineCalculus.Moves.Pieces
import Canon.QuantumHyperbolic.StateSum.Proofs.Hamiltonian

/-!
# States of weights

A linked triangulation is a state of barycentric weights when each of its tetrahedra has the
weights at four vertices for its coordinates. Weights determine their state with a given link up
to isotopy, and finite weights on a closed 3-manifold in which a non-empty link is a union of edges
have one.

## Main definitions

* `SpineCalculus.LinkedTriangulation.IsStateOf`: the tetrahedra are simplices of the weights.

## Main results

* `SpineCalculus.LinkedTriangulation.IsStateOf.nonempty_carrying`: states of transported weights.
* `SpineCalculus.LinkedTriangulation.IsStateOf.isIsotopicTo`: weights determine their state.
* `SpineCalculus.exists_isStateOf`: the state exists.
-/

noncomputable section

open Set Manifold3 QuantumHyperbolic TuraevViro

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {U : Type*}

namespace LinkedTriangulation

/-- Every tetrahedron of `X` has the weights at four vertices for its coordinates. -/
def IsStateOf (X : LinkedTriangulation M) (W : Weights M U) : Prop :=
  ∀ z, ∃ v : Fin 4 → U, ∀ x a, W.weight (v a) (tetMap X.quasiRegular z x) = x.1 a

variable {X Y : LinkedTriangulation M} {W W' : Weights M U}

/-- The four vertices of a tetrahedron are different. -/
theorem injective_of_weight_tetMap {z : X.tri.Tet} {v : Fin 4 → U}
    (hv : ∀ x a, W.weight (v a) (tetMap X.quasiRegular z x) = x.1 a) : Function.Injective v := by
  intro a b h
  by_contra hab
  have ha := hv ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ a
  have hb := hv ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ b
  rw [← h, ha] at hb
  simp [Ne.symm hab] at hb

/-- The carrier of a point of a tetrahedron is made of the vertices with positive coordinate. -/
theorem carrier_tetMap [DecidableEq U] {z : X.tri.Tet} {v : Fin 4 → U}
    (hv : ∀ x a, W.weight (v a) (tetMap X.quasiRegular z x) = x.1 a)
    (x : stdSimplex ℝ (Fin 4)) :
    W.carrier (tetMap X.quasiRegular z x) = (Finset.univ.filter fun a => 0 < x.1 a).image v := by
  refine (Finset.Subset.antisymm (fun u hu => ?_) fun u hu => ?_).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    exact W.mem_carrier.2 (by rw [hv]; exact (Finset.mem_filter.1 ha).2)
  · have hsub : Finset.univ.image v ⊆ Finset.univ.image v ∪ W.carrier (tetMap X.quasiRegular z x) :=
      Finset.subset_union_left
    have hsum : ∑ w ∈ Finset.univ.image v, W.weight w (tetMap X.quasiRegular z x) = 1 := by
      rw [Finset.sum_image fun a _ b _ h => injective_of_weight_tetMap hv h]
      simp only [hv, x.2.2]
    have huv : u ∈ Finset.univ.image v := by
      by_contra h
      have hlt := Finset.sum_lt_sum_of_subset hsub (Finset.mem_union_right _ hu) h
        (W.mem_carrier.1 hu) fun w _ _ => W.weight_nonneg w _
      rw [hsum, Weights.sum_eq_one Finset.subset_union_right] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 huv
    exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a,
      by rw [← hv]; exact W.mem_carrier.1 hu⟩, rfl⟩

/-- An inner point of one tetrahedron is in a tetrahedron with the same vertices, at the same
weights; so a map that transports the weights carries the one tetrahedron onto the other. -/
theorem exists_renamePoint_of_weight (hX : X.IsStateOf W) (hY : Y.IsStateOf W') (f : M ≃ₜ M)
    (hf : ∀ u q, W'.weight u (f q) = W.weight u q) (z : X.tri.Tet) :
    ∃ z' : Y.tri.Tet, ∃ π : Equiv.Perm (Fin 4), ∀ x,
      f (tetMap X.quasiRegular z x) = tetMap Y.quasiRegular z' (renamePoint π x) := by
  classical
  obtain ⟨v, hv⟩ := hX z
  obtain ⟨z', y, hy⟩ := exists_tetMap_eq Y.quasiRegular
    (f (tetMap X.quasiRegular z stdSimplex.barycenter))
  obtain ⟨w, hw⟩ := hY z'
  have hcar : ∀ q, W'.carrier (f q) = W.carrier q := fun q => Finset.ext fun u => by
    rw [W'.mem_carrier, W.mem_carrier, hf]
  have he : (Finset.univ.filter fun a => 0 < y.1 a).image w = Finset.univ.image v := by
    rw [← carrier_tetMap hw, hy, hcar, carrier_tetMap hv, Finset.filter_true_of_mem]
    exact fun a _ => lt_of_lt_of_eq (by norm_num) (barycenter_four a).symm
  have he' : Finset.univ.image w = Finset.univ.image v := by
    refine (Finset.eq_of_subset_of_card_le (he ▸ Finset.image_subset_image
      (Finset.filter_subset _ _)) ?_).symm
    rw [Finset.card_image_of_injective _ (injective_of_weight_tetMap hv),
      Finset.card_image_of_injective _ (injective_of_weight_tetMap hw)]
  have hex : ∀ a, ∃ b, w b = v a := fun a => by
    have h : v a ∈ Finset.univ.image w := by
      rw [he']
      exact Finset.mem_image_of_mem v (Finset.mem_univ a)
    simpa using h
  choose π hπ using hex
  have hπi : Function.Injective π := fun a b h =>
    injective_of_weight_tetMap hv (by rw [← hπ a, h, hπ b])
  refine ⟨z', Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi), fun x =>
    W'.eq_of_weight _ _ fun u => ?_⟩
  rw [hf]
  by_cases hu : u ∈ Finset.univ.image v
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    rw [hv, ← hπ a, hw]
    exact (congrArg x.1 ((Equiv.ofBijective π _).symm_apply_apply a)).symm
  · rw [Weights.weight_eq_zero, Weights.weight_eq_zero]
    · rw [carrier_tetMap hw]
      exact fun h => hu (he' ▸ Finset.image_subset_image (Finset.filter_subset _ _) h)
    · rw [carrier_tetMap hv]
      exact fun h => hu (Finset.image_subset_image (Finset.filter_subset _ _) h)

/-- A homeomorphism that transports the weights and the link carries a state to a state. -/
theorem IsStateOf.nonempty_carrying (hX : X.IsStateOf W) (hY : Y.IsStateOf W') (f : M ≃ₜ M)
    (hf : ∀ u q, W'.weight u (f q) = W.weight u q) (hc : f '' X.carrier = Y.carrier) :
    Nonempty (Carrying f X Y) := by
  choose e π he using exists_renamePoint_of_weight hX hY f hf
  have hinj : Function.Injective e := fun z w h => by
    have h1 := he z stdSimplex.barycenter
    have h2 := he w (renamePoint ((π w)⁻¹ * π z) stdSimplex.barycenter)
    rw [renamePoint_renamePoint, mul_inv_cancel_left, ← h] at h2
    exact (eq_of_tetMap_eq_of_forall_ne_zero X.quasiRegular (renamePoint_barycenter_ne_zero 1)
      (f.injective (h1.trans h2.symm))).1
  have hsurj : Function.Surjective e := fun z' => by
    obtain ⟨z, ρ, hz⟩ := exists_renamePoint_of_weight hY hX f.symm
      (fun u q => by rw [← hf, f.apply_symm_apply]) z'
    refine ⟨z, (eq_of_tetMap_eq_of_forall_ne_zero Y.quasiRegular
      (x := renamePoint (π z * ρ) stdSimplex.barycenter) (renamePoint_barycenter_ne_zero _)
      (y := stdSimplex.barycenter) ?_).1⟩
    refine (he z (renamePoint ρ stdSimplex.barycenter)).symm.trans ?_
    rw [← hz, f.apply_symm_apply]
  exact ⟨Carrying.ofImageCarrier (Equiv.ofBijective e ⟨hinj, hsurj⟩) π he hc⟩

/-- Weights determine their state with a given link up to isotopy. -/
theorem IsStateOf.isIsotopicTo (hX : X.IsStateOf W) (hY : Y.IsStateOf W)
    (hc : X.carrier = Y.carrier) : X.IsIsotopicTo Y :=
  let ⟨C⟩ := hX.nonempty_carrying hY (Homeomorph.refl M) (fun _ _ => rfl) (by simpa using hc)
  IsIsotopicTo.of_carrying C

/-- A state of weights is one of the weights with renamed vertices. -/
theorem IsStateOf.relabel {U' : Type*} [DecidableEq U'] (hX : X.IsStateOf W) (f : U → U')
    (g : U' → U) (hgf : ∀ s ∈ W.faces, ∀ u ∈ s, g (f u) = u) :
    X.IsStateOf (W.relabel f g hgf) := by
  classical
  intro z
  obtain ⟨v, hv⟩ := hX z
  refine ⟨fun a => f (v a), fun x a => ?_⟩
  have hg : g (f (v a)) = v a := by
    refine hgf _ (W.carrier_mem (tetMap X.quasiRegular z stdSimplex.barycenter)) _ ?_
    rw [W.mem_carrier, hv]
    exact lt_of_lt_of_eq (by norm_num) (barycenter_four a).symm
  show (if f (g (f (v a))) = f (v a) then W.weight (g (f (v a))) _ else 0) = _
  rw [hg, if_pos rfl, hv]

/-- A state of weights with renamed vertices is one of the weights. -/
theorem IsStateOf.of_relabel {U' : Type*} [DecidableEq U'] (f : U → U') (g : U' → U)
    (hgf : ∀ s ∈ W.faces, ∀ u ∈ s, g (f u) = u) (hX : X.IsStateOf (W.relabel f g hgf)) :
    X.IsStateOf W := by
  classical
  intro z
  obtain ⟨v, hv⟩ := hX z
  refine ⟨fun a => g (v a), fun x a => ?_⟩
  have hf : f (g (v a)) = v a := by
    have h := hv stdSimplex.barycenter a
    by_contra hne
    simp only [Weights.relabel, if_neg hne] at h
    exact (show (0 : ℝ) ≠ 1 / 4 by norm_num) (h.trans (barycenter_four a))
  have := hv x a
  simpa only [Weights.relabel, if_pos hf] using this

end LinkedTriangulation

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Set M}

/-- Finite weights on natural numbers in which a link is a union of edges have a state. -/
private theorem exists_isStateOf_nat {W : Weights M ℕ} (hfin : W.faces.Finite)
    {H : Finset (Finset ℕ)} (hH : IsLinkEdges W H L) (hne : L.Nonempty) :
    ∃ X : LinkedTriangulation M, X.carrier = L ∧ X.IsStateOf W := by
  classical
  set T := hfin.toFinset.filter fun t => t.card = 4
  have hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4 := fun t => by simp [T]
  obtain ⟨htri, hconn, hfan, hcov⟩ := exists_tetrahedronLinks hT hfin
  obtain ⟨G, hG, v, hv, -, hsurj, -, hedge, hpt, hrange⟩ :=
    exists_gluedTetrahedra_of_cover (fun p => hcov _ (W.carrier_mem p)) hT htri hconn hfan
  have hv' := fun t => (hv t).injective
  obtain ⟨E, hE, hncard, hunion⟩ := exists_linkEdges_of_isLinkEdges (fun e he => by
    obtain ⟨c, hc, hec⟩ := hcov e (hH.mem_faces e he)
    obtain ⟨t, rfl⟩ := (hsurj c).1 hc
    obtain ⟨r, -, rfl⟩ := Finset.subset_image_iff.1 hec
    exact ⟨t, ⟨r, by rw [← Finset.card_image_of_injective _ (hv' t), hH.card_eq_two _ he]⟩, rfl⟩)
    hH hpt hv' hrange hedge
  have hq : G.IsQuasiRegular := isQuasiRegular_of_weight hG hpt
  refine ⟨⟨G, hq, E, fun t a => ?_, ?_⟩, hunion, fun t => ⟨v t, fun x a =>
    weight_tetrahedronMap hpt t _ a⟩⟩
  · have h := hncard t a (simplexPoint hq t ⟨_, single_mem_stdSimplex ℝ a⟩) rfl
    have hset : {e ∈ E | cornerPoint hq t a ∈ edgeEnds hq e} =
        {e ∈ E | cornerPoint hq t a ∈ G.edgeSet e} := by
      ext e
      exact and_congr_right fun _ => (cornerPoint_mem_edgeSet_iff hq t a e).symm
    rw [hset, show {e ∈ E | cornerPoint hq t a ∈ G.edgeSet e}.ncard = _ from h]
    exact (hH.degree _).symm
  · obtain ⟨p, hp⟩ := hne
    rw [← hunion] at hp
    obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hp
    exact ⟨e, he⟩

/-- **States exist.** Finite weights on a closed 3-manifold in which a non-empty link is a union
of edges, two or none at each vertex, have a state with this link. -/
theorem exists_isStateOf [DecidableEq U] {W : Weights M U} (hfin : W.faces.Finite)
    {H : Finset (Finset U)} (hH : IsLinkEdges W H L) (hne : L.Nonempty) :
    ∃ X : LinkedTriangulation M, X.carrier = L ∧ X.IsStateOf W := by
  classical
  obtain ⟨p, -⟩ := id hne
  obtain ⟨u₀, -⟩ := W.carrier_nonempty (p := p)
  let V₀ := hfin.toFinset.biUnion id
  let f : U → ℕ := fun u => if h : u ∈ V₀ then (V₀.equivFin ⟨u, h⟩ : ℕ) else V₀.card
  let g : ℕ → U := fun n => if h : n < V₀.card then (V₀.equivFin.symm ⟨n, h⟩ : U) else u₀
  have hgf : ∀ s ∈ W.faces, ∀ u ∈ s, g (f u) = u := fun s hs u hu => by
    have h : u ∈ V₀ := Finset.mem_biUnion.2 ⟨s, hfin.mem_toFinset.2 hs, hu⟩
    simp [f, g, h]
  obtain ⟨X, hc, hX⟩ := exists_isStateOf_nat (W := W.relabel f g hgf) (hfin.image _)
    (hH.relabel f g hgf) hne
  exact ⟨X, hc, hX.of_relabel f g hgf⟩

end SpineCalculus

end
