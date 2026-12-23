/-
Tests for the splitting homomorphism of stated SLn skein algebras.
-/
import Canon.Skein.SLn.Splitting
import Canon.Lemmas.SLnSkein.StripPieces
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.EdgeGluingWall
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Surface.EdgeGluingSeam
import Canon.Skein.Splitting.Witnesses.StripHalves
import Canon.Surface.EdgeGluing.Sanity

/-!
# Tests for the splitting homomorphism of stated `SLₙ` skein algebras

* The cut of the bigon, the strip `[0, 1] × ℝ`, along its middle line into two bigons is the
  example.  The segment across the strip with the states `i`, `j` at its ends has exactly `n`
  lifts, the segments across the two halves with the states `i, k` and `k, j`, so a splitting
  homomorphism sends its class to the sum over `k` of their classes: the comultiplication of
  matrix entries.
* In general the sum is over all functions from the crossings with the arc to the states, there
  is at most one splitting homomorphism, a web with a vertex over the arc has no lift, and the
  notion is symmetric in the two edges.
* For `n ≥ 2` every gluing of two boundary edges has exactly one splitting homomorphism, the
  splitting theorem of the source; so the cut of the plane along a line into two half-planes has
  one.
* There is no splitting homomorphism along the identity map, or for the reversed orientation.
-/

namespace Skein.SLnSplittingSanity

universe u

noncomputable section

open scoped Manifold ContDiff
open Set StripPieces FramedWeb StatedSLnSkein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {n : ℕ} {v : Rˣ} {a b : Set S₀} {pr : S₀ → S}

omit [FiniteDimensional ℝ E] in
/-- Along the identity map, which cuts nothing, a web is its only lift. -/
theorem lifts_id (W : FramedWeb I S n) : lifts id W = {W} := by
  have hid : tangentPairMap (J := I.prod 𝓘(ℝ, ℝ)) (J' := I.prod 𝓘(ℝ, ℝ))
      (Prod.map (id : S → S) (id : ℝ → ℝ)) = id := by
    funext x
    simp only [Prod.map_id, tangentPairMap, mfderiv_id]
    rfl
  ext U
  simp only [lifts, mem_singleton_iff, mem_ofPred_eq]
  rw [hid]
  simp only [preimage_id, Prod.map_id, id_eq]
  refine ⟨fun ⟨hf, hv, hs, _⟩ => FramedWeb.ext hf hv (funext fun k => ?_), ?_⟩
  · ext p
    exact ⟨fun hp => (hs k p (U.states_subset hp).2).1 hp,
      fun hp => (hs k p (W.states_subset hp).2).2 hp⟩
  · rintro rfl
    exact ⟨rfl, rfl, fun _ _ _ => Iff.rfl, fun k x y h e => e ▸ Iff.rfl⟩

/-- There is no splitting homomorphism along the identity map, which glues nothing. -/
theorem not_isSplittingHom_id (a b : Set S)
    (θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o R v) :
    ¬ StatedSLnSkein.IsSplittingHom a b id θ := fun h =>
  Surface.EdgeGluingSanity.not_isEdgeGluing_id o o a b h.1

/-- There is no splitting homomorphism along the identity map of the bigon. -/
theorem not_isSplittingHom_id_bigon :
    ∀ (R : Type) [CommRing R] (v : Rˣ) (a b : Set Strip)
      (θ : StatedSLnSkein 2 Bigon.orientation R v →ₐ[R] StatedSLnSkein 2 Bigon.orientation R v),
      ¬ StatedSLnSkein.IsSplittingHom a b id θ := fun _ _ _ a b θ => not_isSplittingHom_id a b θ

/-- There is no splitting homomorphism onto the surface with the opposite orientation. -/
theorem not_isSplittingHom_neg (h : Surface.IsEdgeGluing o₀ o a b pr)
    (θ : StatedSLnSkein n (-o) R v →ₐ[R] StatedSLnSkein n o₀ R v) :
    ¬ StatedSLnSkein.IsSplittingHom a b pr θ := fun h' =>
  Surface.EdgeGluingSanity.not_isEdgeGluing_neg h h'.1

/-- The notion is symmetric in the two edges that are glued. -/
theorem isSplittingHom_comm (θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v) :
    StatedSLnSkein.IsSplittingHom a b pr θ ↔ StatedSLnSkein.IsSplittingHom b a pr θ :=
  and_congr_left' Surface.EdgeGluingSanity.isEdgeGluing_comm

omit [FiniteDimensional ℝ E] in
/-- A web with a vertex over the arc of gluing has no lift. -/
theorem lifts_eq_empty_of_vertex (h : Surface.IsEdgeGluing o₀ o a b pr) {W : FramedWeb I S n}
    {p : S₀ × ℝ} (hp : p.1 ∈ a) (hW : Prod.map pr id p ∈ W.vertices) : lifts pr W = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun U hU => ?_
  have hU' : p ∈ U.vertices := hU.2.1.symm ▸ hW
  obtain ⟨nC, nE, c, e, s, -, -, hv, -⟩ := U.exists_param
  rw [hv] at hU'
  exact Set.disjoint_left.1 I.disjoint_interior_boundary hU'.1
    ((Surface.EdgeGluingSanity.subset_boundary_of_isEdgeGluing h).1 hp)

/-- The splitting homomorphism sends the class of the empty web to that of the empty web. -/
theorem apply_empty {θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v}
    (h : StatedSLnSkein.IsSplittingHom a b pr θ) : θ (mk o R v ∅) = mk o₀ R v ∅ := by
  rw [h.2 _ (by rw [lifts_empty]; exact singleton_nonempty _), lifts_empty, finsum_mem_singleton]

end General

section HalfPlane

variable {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {R : Type*} [CommRing R] {n : ℕ} {v : Rˣ}
  {a b : Set S₀} {pr : S₀ → S}

/-- Every web of the glued surface is isotopic to one that has lifts. -/
theorem exists_isotopic_lifts_nonempty (hn : 0 < n) (h : Surface.IsEdgeGluing o₀ o a b pr)
    (W : FramedWeb (𝓡∂ 2) S n) : ∃ W', W.Isotopic W' ∧ (lifts pr W').Nonempty := by
  have := h.t2Space
  have := h.t2Space_source
  obtain ⟨nC, nE, c, e, s, W', hi, hp, hf, hv, -, hT⟩ :=
    SLnCut.exists_isotopic_isTransverseDrawing finrank_euclideanSpace_fin o h.isCutMap.isClosed_wall
      (fun x hx => by
        obtain ⟨e, ψ, he, hx', -⟩ :=
          KRel.exists_isWallChart finrank_euclideanSpace_fin o h.isWallCurve hx Filter.univ_mem
        exact ⟨e, ψ, he, hx'⟩) W
  exact ⟨W', hi, h.isCutMap.lifts_nonempty_of_isTransverseDrawing hn hp hT hf hv⟩

/-- There is at most one splitting homomorphism. -/
theorem eq_of_isSplittingHom (hn : 0 < n)
    {θ θ' : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v}
    (h : StatedSLnSkein.IsSplittingHom a b pr θ)
    (h' : StatedSLnSkein.IsSplittingHom a b pr θ') : θ = θ' :=
  algHom_ext fun W => by
    obtain ⟨W', hi, hW'⟩ := exists_isotopic_lifts_nonempty hn h.1 W
    rw [mk_eq_of_isotopic hi, h.2 W' hW', h'.2 W' hW']

/-- The sum over lifts has one term for each choice of states at the crossings with the arc, and
in each term the two points over a crossing carry the state chosen there. -/
theorem exists_apply_eq_sum_states {θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v}
    (h : StatedSLnSkein.IsSplittingHom a b pr θ)
    {W : FramedWeb (𝓡∂ 2) S n} (hW : (lifts pr W).Nonempty) :
    ∃ L : (W.crossings (pr '' a) → Fin n) → FramedWeb (𝓡∂ 2) S₀ n, Function.Injective L ∧
      range L = lifts pr W ∧
      (∀ σ k (p : S₀ × ℝ), pr p.1 ∈ pr '' a → (p ∈ (L σ).states k ↔
        ∃ hq : Prod.map pr id p ∈ W.crossings (pr '' a), σ ⟨_, hq⟩ = k)) ∧
      θ (mk o R v W) = ∑ᶠ σ, mk o₀ R v (L σ) := by
  obtain ⟨L, hL⟩ := h.1.isCutMap.exists_liftsEquiv hW
  have hi : Function.Injective fun σ => (L σ).1 := Subtype.val_injective.comp L.injective
  have hr : range (fun σ => (L σ).1) = lifts pr W := by
    ext U
    refine ⟨?_, fun hU => ⟨L.symm ⟨U, hU⟩, by simp⟩⟩
    rintro ⟨σ, rfl⟩
    exact (L σ).2
  refine ⟨fun σ => (L σ).1, hi, hr, hL, ?_⟩
  rw [h.2 W hW]
  exact (finsum_mem_congr hr.symm fun _ _ => rfl).trans (finsum_mem_range hi)

/-- **The splitting homomorphism exists and is unique.**  For `n ≥ 2` every gluing of two boundary
edges has exactly one splitting homomorphism: the sum of the lifts does not change when a web with
lifts is replaced by an isotopic one, or by the other side of a relation. -/
theorem existsUnique_isSplittingHom (hn : 2 ≤ n) (h : Surface.IsEdgeGluing o₀ o a b pr) :
    ∃! θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v,
      StatedSLnSkein.IsSplittingHom a b pr θ :=
  h.existsUnique_isSLnSplittingHom hn v

/-- **The plane cut along a line has its splitting homomorphism.**  Two closed half-planes are glued
along their boundary lines to the plane, the second one after a half turn; for `n ≥ 2` this cut has
exactly one splitting homomorphism. -/
theorem existsUnique_isSplittingHom_halfPlanes (hn : 2 ≤ n)
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃! θ : StatedSLnSkein n
        (Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w)) R v →ₐ[R]
      StatedSLnSkein n
        ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w)) R v,
      StatedSLnSkein.IsSplittingHom (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ ∘
          Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
            (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) θ :=
  existsUnique_isSplittingHom hn
    (Surface.EdgeGluingSanity.isEdgeGluing_halfPlanes_overHalfSpace w)

end HalfPlane

section Bigon

/-- The two halves of the bigon glue two boundary edges of two bigons. -/
theorem isEdgeGluing_bigon :
    Surface.IsEdgeGluing (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
      (Sum.inl '' {z : Strip | (z.1 : ℝ) = 1}) (Sum.inr '' {z : Strip | (z.1 : ℝ) = 0}) halves :=
  StripHalves.isEdgeGluing

/-- **The lifts of the segment across the bigon.**  With the states `i` and `j` at its ends they
are the segments across the two halves with the states `i, k` and `k, j`, for the `n` states
`k`. -/
theorem lifts_lineWeb (n : ℕ) (i j : Fin n) :
    lifts halves (lineWeb n i j) = range fun k => piecesWeb n i k k j := by
  have hbot : base ⊥ ∈ stripModel.boundary Strip := base_mem_boundary false
  have htop : base ⊤ ∈ stripModel.boundary Strip := base_mem_boundary true
  have hl := halves_inl_bot
  have hr := halves_inr_top
  ext U
  constructor
  · rintro ⟨hf, hv, hb, hg⟩
    have hcar : ∀ {W : FramedWeb stripModel (Strip ⊕ Strip) n}, W.frames = U.frames →
        W.carrier = U.carrier := fun hW => congrArg (Sigma.fst '' ·) hW
    have hfr : ∀ k, (piecesWeb n i k k j).frames = U.frames := fun k =>
      (frames_piecesWeb i k k j i j).trans hf.symm
    have hend : ∀ m, endPoint m ∈ U.carrier ∧
        (endPoint m).1 ∈ stripModel.boundary (Strip ⊕ Strip) := fun m => by
      have h := (piecesWeb n i i i j).states_subset
        (mem_states_piecesWeb.2 ⟨m, rfl, rfl⟩)
      exact ⟨hcar (hfr i) ▸ h.1, h.2⟩
    have hst : ∀ m, ∃! k, endPoint m ∈ U.states k := fun m =>
      U.existsUnique_states (hend m).1 (hend m).2
    obtain ⟨k, hk, hku⟩ := hst 1
    refine ⟨k, (FramedWeb.ext ((hfr k).symm) ?_ (funext fun l => ?_)).symm⟩
    · rw [hv, vertices_lineWeb, preimage_empty, vertices_piecesWeb]
    have h0 : endPoint 0 ∈ U.states i :=
      (hb i (Sum.inl (base ⊥), 0) (by rw [hl]; exact hbot)).2
        (mem_states_lineWeb.2 (Or.inl ⟨Prod.ext hl rfl, rfl⟩))
    have h3 : endPoint 3 ∈ U.states j :=
      (hb j (Sum.inr (base ⊤), 0) (by rw [hr]; exact htop)).2
        (mem_states_lineWeb.2 (Or.inr ⟨Prod.ext hr rfl, rfl⟩))
    have h2 : endPoint 2 ∈ U.states k := (hg k _ _ 0 halves_inl_top).1 hk
    have hall : ∀ m, endPoint m ∈ U.states (![i, k, k, j] m) := fun m => by
      fin_cases m <;> assumption
    ext p
    rw [mem_states_piecesWeb]
    refine ⟨fun hp => ?_, ?_⟩
    · obtain ⟨hp1, hp2⟩ := U.states_subset hp
      obtain ⟨l', hl', -⟩ := (piecesWeb n i i i j).existsUnique_states
        ((hcar (hfr i)).symm ▸ hp1) hp2
      obtain ⟨m, rfl, -⟩ := mem_states_piecesWeb.1 hl'
      exact ⟨m, rfl, (hst m).unique hp (hall m)⟩
    · rintro ⟨m, rfl, rfl⟩
      exact hall m
  · rintro ⟨k, rfl⟩
    refine ⟨frames_piecesWeb i k k j i j, by rw [vertices_lineWeb, preimage_empty,
      vertices_piecesWeb], fun l p hp => mem_states_piecesWeb_iff hp, fun l x y h hxy => ?_⟩
    obtain rfl | ⟨z, w, hz, hw, hzw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_or_swap_of_halves_eq hxy
    · exact Iff.rfl
    · exact (mem_states_piecesWeb_glued hz hw hzw h).1.trans
        (mem_states_piecesWeb_glued hz hw hzw h).2.symm
    · exact (mem_states_piecesWeb_glued hz hw hzw h).2.trans
        (mem_states_piecesWeb_glued hz hw hzw h).1.symm

/-- The `n` lifts are different. -/
theorem injective_piecesWeb (n : ℕ) (i j : Fin n) :
    Function.Injective fun k => piecesWeb n i k k j := fun k k' h => by
  have h1 : endPoint 1 ∈ (piecesWeb n i k' k' j).states k :=
    congrArg FramedWeb.states h ▸ mem_states_piecesWeb.2 ⟨1, rfl, rfl⟩
  obtain ⟨m, hm, hk⟩ := mem_states_piecesWeb.1 h1
  rw [← injective_endPoint hm] at hk
  exact hk

/-- The segment across the bigon has `n` lifts. -/
theorem ncard_lifts_lineWeb (n : ℕ) (i j : Fin n) : (lifts halves (lineWeb n i j)).ncard = n := by
  rw [lifts_lineWeb, Set.ncard_range_of_injective (injective_piecesWeb n i j), Nat.card_fin]

/-- A splitting homomorphism of the bigon sends the matrix entry `(i, j)` to the sum over `k` of
the entries `(i, k)` and `(k, j)` in the two halves. -/
theorem apply_lineWeb {R : Type*} [CommRing R] {v : Rˣ} {n : ℕ}
    {θ : StatedSLnSkein n Bigon.orientation R v →ₐ[R]
      StatedSLnSkein n (Bigon.orientation.sum Bigon.orientation) R v}
    {a b : Set (Strip ⊕ Strip)} (h : StatedSLnSkein.IsSplittingHom a b halves θ) (i j : Fin n) :
    θ (mk Bigon.orientation R v (lineWeb n i j)) =
      ∑ k, mk (Bigon.orientation.sum Bigon.orientation) R v (piecesWeb n i k k j) := by
  have hne : (lifts halves (lineWeb n i j)).Nonempty := by
    rw [lifts_lineWeb]
    exact ⟨_, i, rfl⟩
  rw [h.2 _ hne, lifts_lineWeb, finsum_mem_range (injective_piecesWeb n i j),
    finsum_eq_sum_of_fintype]

end Bigon

end

end Skein.SLnSplittingSanity
