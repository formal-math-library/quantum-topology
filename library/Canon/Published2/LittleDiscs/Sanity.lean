/-
Tests for the composition of the operations of the little discs operad.
-/
import Canon.Published2.LittleDiscs
import Canon.Published2.DiscEmbeddings.Round
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for `Published2.LittleDiscs`

* Composition is associative and has the identities of `ofEquiv` as units; the embedding of a
  composite is the composite of the embeddings, which are injective with discs as images.
* Relabelling is composition with bijections; the isometries act by conjugation.
* A framed disc of the plane can be turned.
-/

namespace Published2.LittleDiscsSanity

open Operad Published2.LittleDiscs Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G S S' T T' U V : Type*}

section Composition

variable [Group G] (ρ : G →* (E ≃ₗᵢ[ℝ] E))

/-- The identity of the unit discs is a unit for the composition. -/
theorem id_comp (c : Operation E G S T) : (Operation.ofEquiv (Equiv.refl T)).comp ρ c = c := by
  refine Operation.ext (funext fun s => ?_)
  show (c.slot s).bind _ = c.slot s
  obtain _ | ⟨t, d, g⟩ := c.slot s
  · rfl
  · simp [Operation.ofEquiv, compDisc, moveCentre, LittleDisk.comp]

theorem comp_id (c : Operation E G S T) : c.comp ρ (Operation.ofEquiv (Equiv.refl S)) = c := by
  refine Operation.ext (funext fun s => ?_)
  show (c.slot s).map _ = c.slot s
  obtain _ | ⟨t, d, g⟩ := c.slot s
  · rfl
  · simp [compDisc, moveCentre, LittleDisk.comp]

theorem comp_assoc (c'' : Operation E G U V) (c' : Operation E G T U) (c : Operation E G S T) :
    (c''.comp ρ c').comp ρ c = c''.comp ρ (c'.comp ρ c) := by
  refine Operation.ext (funext fun s => ?_)
  simp only [Operation.comp, Option.bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  rcases c'.slot x.1 with _ | y
  · rfl
  · rcases h : c''.slot y.1 with _ | z <;> simp [h, compDisc_assoc]

/-- Relabelling is composition with the operations of the bijections. -/
theorem relabel_eq_comp (e : S ≃ S') (f : T ≃ T') (c : Operation E G S T) :
    c.relabel e f = (Operation.ofEquiv f).comp ρ (c.comp ρ (Operation.ofEquiv e.symm)) := by
  refine Operation.ext (funext fun s => ?_)
  rcases h : c.slot (e.symm s) with _ | x <;>
    simp [Operation.relabel, Operation.comp, Operation.ofEquiv, h, compDisc, moveCentre,
      LittleDisk.comp]

/-- The point `v` of a disc goes to the point `a (g v) + b`. -/
theorem embedding_apply (c : Operation E G S T) {s : S} {y : T × LittleDisk E × G}
    (h : c.slot s = some y) (hs : (c.slot s).isSome) (v : ball (0 : E) 1) :
    c.embedding ρ (⟨s, hs⟩, v)
      = (y.1, ⟨y.2.1.radius • ρ y.2.2 v + y.2.1.centre, discMap_mem_ball (ρ y.2.2) y.2.1 v.2⟩) := by
  have h' : (c.slot s).get hs = y := Option.get_of_eq_some hs h
  unfold Operation.embedding
  simp only [h']

/-- The embedding of a composite is the composite of the embeddings. -/
theorem embedding_comp (c' : Operation E G T U) (c : Operation E G S T) {s : S}
    (h : ((c'.comp ρ c).slot s).isSome) (v : ball (0 : E) 1) :
    ∃ (hs : (c.slot s).isSome) (ht : (c'.slot (c.embedding ρ (⟨s, hs⟩, v)).1).isSome),
      (c'.comp ρ c).embedding ρ (⟨s, h⟩, v)
        = c'.embedding ρ (⟨_, ht⟩, (c.embedding ρ (⟨s, hs⟩, v)).2) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x, hx, hz'⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz'
  have hs : (c.slot s).isSome := Option.isSome_iff_exists.2 ⟨x, hx⟩
  have e := embedding_apply ρ c hx hs v
  refine ⟨hs, by rw [e, hy]; rfl, ?_⟩
  rw [embedding_apply ρ _ hz h v,
    embedding_apply ρ c' (s := (c.embedding ρ (⟨s, hs⟩, v)).1) (y := y) (by rw [e, hy])]
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [e, compDisc, moveCentre, LittleDisk.comp, smul_smul, add_assoc]

/-- The image of a disc is the open disc with the given radius and centre. -/
theorem range_embedding (c : Operation E G S T) {s : S} {y : T × LittleDisk E × G}
    (h : c.slot s = some y) (hs : (c.slot s).isSome) :
    Set.range (fun v => ((c.embedding ρ (⟨s, hs⟩, v)).2 : E)) = ball y.2.1.centre y.2.1.radius := by
  simp only [embedding_apply ρ c h]
  have hr := y.2.1.radius_pos
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    have hv := mem_ball_zero_iff.1 v.2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hv
  · intro hz
    rw [mem_ball, dist_eq_norm] at hz
    refine ⟨⟨(ρ y.2.2).symm (y.2.1.radius⁻¹ • (z - y.2.1.centre)), ?_⟩, ?_⟩
    · rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_smul, norm_inv,
        Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr]
    · simp [smul_smul, hr.ne']

/-- The embedding of an operation is injective. -/
theorem embedding_injective (c : Operation E G S T) : Function.Injective (c.embedding ρ) := by
  rintro ⟨⟨s, hs⟩, v⟩ ⟨⟨s', hs'⟩, v'⟩ h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hs'
  have e := congrArg (fun x => (x.2 : E)) h
  by_cases hss : s = s'
  · subst hss
    simp only [embedding_apply ρ c hy, add_left_inj] at e
    have := (ρ y.2.2).injective (smul_right_injective E y.2.1.radius_pos.ne' e)
    rw [Subtype.ext this]
  · have h1 := range_embedding ρ c hy hs ▸ Set.mem_range_self v
    have h2 := range_embedding ρ c hy' hs' ▸ Set.mem_range_self v'
    have ht : y.1 = y'.1 := by
      have := congrArg Prod.fst h
      rwa [embedding_apply ρ c hy, embedding_apply ρ c hy'] at this
    obtain ⟨t, d⟩ := y
    obtain ⟨t', d'⟩ := y'
    obtain rfl : t = t' := ht
    exact (Set.disjoint_left.1 (c.apart s s' t d d' hss hy hy') h1 (by rw [e]; exact h2)).elim

/-- The operation of a bijection moves whole discs. -/
theorem embedding_ofEquiv (e : S ≃ T) {s : S}
    (hs : ((Operation.ofEquiv e : Operation E G S T).slot s).isSome) (v : ball (0 : E) 1) :
    (Operation.ofEquiv e).embedding ρ (⟨s, hs⟩, v) = (e s, v) := by
  refine (embedding_apply ρ _ rfl hs v).trans (Prod.ext rfl (Subtype.ext ?_))
  simp

end Composition

/-- The isometries act by conjugation: the disc of a point moved by `φ` contains the moved point. -/
theorem embedding_rotate (φ : E ≃ₗᵢ[ℝ] E) (c : Operation E Unit S T) {s : S}
    (hs : (c.slot s).isSome) (hs' : ((c.rotate φ).slot s).isSome) (v w : ball (0 : E) 1)
    (hw : (w : E) = φ v) :
    ((c.rotate φ).embedding 1 (⟨s, hs'⟩, w)).1 = (c.embedding 1 (⟨s, hs⟩, v)).1 ∧
      ((c.rotate φ).embedding 1 (⟨s, hs'⟩, w)).2.1 = φ (c.embedding 1 (⟨s, hs⟩, v)).2 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have hy' : (c.rotate φ).slot s = some (y.1, moveCentre φ y.2.1, ()) := by
    simp [Operation.rotate, hy]
  rw [embedding_apply 1 c hy, embedding_apply 1 _ hy']
  exact ⟨rfl, by simp [moveCentre, hw]⟩

/-- The isometries respect the composition. -/
theorem rotate_comp (φ : E ≃ₗᵢ[ℝ] E) (c' : Operation E Unit T U) (c : Operation E Unit S T) :
    (c'.comp 1 c).rotate φ = (c'.rotate φ).comp 1 (c.rotate φ) := by
  refine Operation.ext (funext fun s => ?_)
  rcases h : c.slot s with _ | x
  · simp [Operation.comp, Operation.rotate, h]
  · rcases h' : c'.slot x.1 with _ | y <;>
      simp [Operation.comp, Operation.rotate, h, h', compDisc, moveCentre, LittleDisk.comp]

/-- When the frames are rotations, the discs are embedded by projective isometries that preserve the
orientation. -/
theorem isOrientedProjectiveIsometry_embedding [Group G] {n : ℕ}
    (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hρ : ∀ g, 0 < LinearMap.det
      ((ρ g).toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (c : Operation (EuclideanSpace ℝ (Fin n)) G S T) {s : S} (hs : (c.slot s).isSome) :
    DiscEmbeddings.IsOrientedProjectiveIsometry fun v => (c.embedding ρ (⟨s, hs⟩, v)).2 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have h := y.2.1.radius_add_norm_le
  have hr := y.2.1.radius_pos
  refine ⟨ρ y.2.2, y.2.1.radius, ⟨y.2.1.centre, mem_ball_zero_iff.2 (by linarith)⟩, hρ _, hr,
    fun v => ?_⟩
  exact (congrArg (fun x => (x.2 : EuclideanSpace ℝ (Fin n))) (embedding_apply ρ c hy hs v)).trans
    (add_comm _ _)

/-- A unit disc of the plane with the frame `a` is turned in its place by the rotation `a`. -/
theorem embedding_rotation (a : Circle) (c : Operation ℂ Circle Unit Unit)
    (hc : c.slot () = some ((), ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, a))
    (h : (c.slot ()).isSome) (z : ball (0 : ℂ) 1) :
    ((c.embedding rotation (⟨(), h⟩, z)).2 : ℂ) = a * z := by
  rw [embedding_apply rotation c hc]
  simp

end Published2.LittleDiscsSanity
