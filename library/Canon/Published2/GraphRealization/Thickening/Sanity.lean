import Canon.Lemmas.Links2.Graph.Annulus
import Canon.Published2.FatGraph.Face
import Canon.Published2.GraphRealization.Thickening
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Basic

/-!
# Tests for the surface of a fat graph

The fat graph is embedded as a closed subspace onto which the surface retracts by deformation, and
its complement has one component for each face.
-/

noncomputable section

namespace Published2.FatGraph.ThickeningSanity

open Set unitInterval NNReal Graph Realization Thickening GraphHomology

variable {V L : Type*} (Γ : FatGraph V L)

/-! ### The faces -/

/-- Test helper: the face of a vertex without edges. -/
def vertexFace (v : {v : V // ∀ e, Γ.target e ≠ v}) : Face Γ := .inr v

/-- Test helper: the face in which a point outside the spine lies. -/
def face : Thickening Γ → Option (Face Γ) :=
  Quot.lift (Sum.elim (fun _ => none) (Sum.elim
    (fun p => if p.2.2 = 0 then none else some (faceOf Γ p.1))
    fun p => if p.2 = 0 then none else some (vertexFace Γ p.1))) fun _ _ h => by
    rcases h with ⟨e, t, rfl, rfl⟩ | ⟨e, y, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · simp
    · have h : faceOf Γ (Γ.facePerm e) = faceOf Γ e := congrArg Sum.inl (Quotient.sound
        (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
      simp [h]
    · simp

variable {Γ}

theorem face_spine (p : Realization Γ.toLinkGraph) : face Γ (spine Γ p) = none := rfl

theorem face_strip (e : L) (t : I) {y : ℝ≥0} (hy : y ≠ 0) :
    face Γ (strip Γ e t y) = some (faceOf Γ e) := if_neg hy

theorem face_plane (v : {v : V // ∀ e, Γ.target e ≠ v}) {z : ℂ} (hz : z ≠ 0) :
    face Γ (plane Γ v z) = some (vertexFace Γ v) := if_neg hz

theorem face_eq_none_iff {x : Thickening Γ} : face Γ x = none ↔ x ∈ range (spine Γ) := by
  constructor
  · intro h
    rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, z, rfl⟩
    · exact ⟨p, rfl⟩
    · by_cases hy : y = 0
      · exact ⟨_, (hy ▸ strip_zero e t).symm⟩
      · simp [face_strip e t hy] at h
    · by_cases hz : z = 0
      · exact ⟨_, (hz ▸ plane_zero v).symm⟩
      · simp [face_plane v hz] at h
  · rintro ⟨p, rfl⟩
    rfl

/-- Test helper: the points of one face form an open set. -/
theorem isOpen_face (f : Face Γ) : IsOpen {x | face Γ x = some f} := by
  refine (isQuotientMap_quot_mk (r := ThickeningGlue Γ)).isOpen_preimage.1 ?_
  rw [isOpen_sum_iff, isOpen_sum_iff, isOpen_sigma_iff, isOpen_sigma_iff]
  refine ⟨?_, fun e => ?_, fun v => ?_⟩
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun p hp => nomatch (hp : none = some f)
  · have h : IsOpen {p : I × ℝ≥0 | p.2 ≠ 0 ∧ faceOf Γ e = f} :=
      (isOpen_ne_fun continuous_snd continuous_const).and isOpen_const
    convert h using 1
    ext p
    change (if p.2 = 0 then none else some (faceOf Γ e)) = some f ↔ _
    simp
  · have h : IsOpen {p : ℂ | p ≠ 0 ∧ vertexFace Γ v = f} := isOpen_ne.and isOpen_const
    convert h using 1
    ext p
    change (if p = 0 then none else some (vertexFace Γ v)) = some f ↔ _
    simp

/-- Test helper: the points of one strip outside the spine are joined outside the spine. -/
theorem joinedIn_strip (e : L) (t u : I) {y z : ℝ≥0} (hy : y ≠ 0) (hz : z ≠ 0) :
    JoinedIn (range (spine Γ))ᶜ (strip Γ e t y) (strip Γ e u z) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have h : IsPathConnected
      (range fun p : I × ℝ => strip Γ e p.1 ⟨Real.exp p.2, (Real.exp_pos _).le⟩) :=
    isPathConnected_range ((continuous_strip e).comp (continuous_fst.prodMk
      ((Real.continuous_exp.comp continuous_snd).subtype_mk _)))
  refine (h.joinedIn _ ⟨(t, Real.log y), ?_⟩ _ ⟨(u, Real.log z), ?_⟩).mono ?_
  · exact congrArg (strip Γ e t)
      (NNReal.eq (Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy))))
  · exact congrArg (strip Γ e u)
      (NNReal.eq (Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hz))))
  · rintro _ ⟨p, rfl⟩ hp
    have h0 : (⟨Real.exp p.2, (Real.exp_pos _).le⟩ : ℝ≥0) ≠ 0 := fun h =>
      (Real.exp_pos p.2).ne' (congrArg NNReal.toReal h)
    rw [← face_eq_none_iff, face_strip _ _ h0] at hp
    simp at hp

/-- Test helper: the points of one plane outside its centre are joined outside the spine. -/
theorem joinedIn_plane (v : {v : V // ∀ e, Γ.target e ≠ v}) {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) :
    JoinedIn (range (spine Γ))ᶜ (plane Γ v y) (plane Γ v z) := by
  have h : IsPathConnected (range fun p : ℂ => plane Γ v (Complex.exp p)) :=
    isPathConnected_range ((continuous_plane v).comp Complex.continuous_exp)
  refine (h.joinedIn _ ⟨Complex.log y, ?_⟩ _ ⟨Complex.log z, ?_⟩).mono ?_
  · exact congrArg (plane Γ v) (Complex.exp_log hy)
  · exact congrArg (plane Γ v) (Complex.exp_log hz)
  · rintro _ ⟨p, rfl⟩ hp
    rw [← face_eq_none_iff, face_plane _ (Complex.exp_ne_zero p)] at hp
    simp at hp

/-- Test helper: the strips of one face are joined outside the spine. -/
theorem joinedIn_of_sameCycle {e e' : L} (h : Γ.facePerm.SameCycle e e') :
    JoinedIn (range (spine Γ))ᶜ (strip Γ e 0 1) (strip Γ e' 0 1) := by
  have h1 (e : L) : JoinedIn (range (spine Γ))ᶜ (strip Γ e 0 1) (strip Γ (Γ.facePerm e) 0 1) :=
    strip_one e 1 ▸ joinedIn_strip e 0 1 one_ne_zero one_ne_zero
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => exact joinedIn_strip e 0 0 one_ne_zero one_ne_zero
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one]
    exact ih.trans (h1 _)
  | pred n ih =>
    refine ih.trans (.symm ?_)
    convert h1 _ using 2
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
    ring_nf

/-- Test helper: a point outside the spine is joined to a point of a strip or a plane of its
face. -/
theorem exists_joinedIn {x : Thickening Γ} (hx : x ∉ range (spine Γ)) :
    (∃ e, face Γ x = some (faceOf Γ e) ∧ JoinedIn (range (spine Γ))ᶜ x (strip Γ e 0 1)) ∨
      ∃ v, face Γ x = some (vertexFace Γ v) ∧ JoinedIn (range (spine Γ))ᶜ x (plane Γ v 1) := by
  rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, z, rfl⟩
  · exact (hx ⟨p, rfl⟩).elim
  · have hy : y ≠ 0 := fun hy => hx ⟨_, (hy ▸ strip_zero e t).symm⟩
    exact .inl ⟨e, face_strip e t hy, joinedIn_strip e t 0 hy one_ne_zero⟩
  · have hz : z ≠ 0 := fun hz => hx ⟨_, (hz ▸ plane_zero v).symm⟩
    exact .inr ⟨v, face_plane v hz, joinedIn_plane v hz one_ne_zero⟩

/-- **The faces.**  The complement of the spine has one component for each face. -/
theorem joinedIn_iff {x y : Thickening Γ} (hx : x ∉ range (spine Γ)) (hy : y ∉ range (spine Γ)) :
    JoinedIn (range (spine Γ))ᶜ x y ↔ face Γ x = face Γ y := by
  constructor
  · rintro ⟨γ, hγ⟩
    have h : IsLocallyConstant fun t => face Γ (γ t) :=
      IsLocallyConstant.iff_exists_open _ |>.2 fun t => by
        obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (mt face_eq_none_iff.1 (hγ t))
        exact ⟨γ ⁻¹' {x | face Γ x = some f}, (isOpen_face f).preimage γ.continuous, hf,
          fun u hu => Eq.trans hu hf.symm⟩
    simpa using h.apply_eq_of_preconnectedSpace 0 1
  · intro h
    rcases exists_joinedIn hx with ⟨e, he, hxe⟩ | ⟨v, hv, hxv⟩ <;>
      rcases exists_joinedIn hy with ⟨e', he', hye⟩ | ⟨v', hv', hyv⟩
    · refine hxe.trans (.trans (joinedIn_of_sameCycle ?_) hye.symm)
      exact Quotient.exact
        (Sum.inl_injective (Option.some_injective _ (he.symm.trans (h.trans he'))))
    · exact nomatch Option.some_injective _ (he.symm.trans (h.trans hv'))
    · exact nomatch Option.some_injective _ (hv.symm.trans (h.trans he'))
    · cases Sum.inr_injective (Option.some_injective _ (hv.symm.trans (h.trans hv')))
      exact hxv.trans hyv.symm

/-! ### The spine -/

/-- The graph is a closed subspace of its surface. -/
theorem isClosedEmbedding_spine : Topology.IsClosedEmbedding (spine Γ) := by
  refine ⟨Function.LeftInverse.isEmbedding retraction_spine (retraction Γ).continuous
    (spine Γ).continuous, ⟨?_⟩⟩
  convert isOpen_iUnion isOpen_face using 1
  ext x
  rw [mem_compl_iff, ← face_eq_none_iff, ← ne_eq, Option.ne_none_iff_exists', mem_iUnion]
  rfl

/-- **The spine.**  The surface retracts to the graph by a deformation that does not move the
graph. -/
theorem homotopicRel_retraction :
    ((spine Γ).comp (retraction Γ)).HomotopicRel (ContinuousMap.id _) (range (spine Γ)) := by
  let c (s : I) : ℝ≥0 := ⟨s, s.2.1⟩
  have hc : Continuous c := continuous_subtype_val.subtype_mk _
  have hc0 : c 0 = 0 := rfl
  have hc1 : c 1 = 1 := rfl
  let F : C(Thickening Γ, C(I, Thickening Γ)) := Thickening.lift
    ⟨fun p => .const I (spine Γ p), ContinuousMap.continuous_const'.comp (spine Γ).continuous⟩
    (fun e => ContinuousMap.curry ⟨fun q : (I × ℝ≥0) × I => strip Γ e q.1.1 (c q.2 * q.1.2),
      (continuous_strip e).comp (by fun_prop : Continuous fun q : (I × ℝ≥0) × I =>
        (q.1.1, c q.2 * q.1.2))⟩)
    (fun v => ContinuousMap.curry ⟨fun q : ℂ × I => plane Γ v (c q.2 • q.1),
      (continuous_plane v).comp (by fun_prop)⟩)
    (fun e t => by
      ext s
      simp [strip_zero])
    (fun e y => by
      ext s
      exact strip_one e _)
    fun v => by
      ext s
      simp [plane_zero]
  refine ⟨⟨⟨F.uncurry.comp .prodSwap, fun x => ?_, fun x => ?_⟩, ?_⟩⟩
  · rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, z, rfl⟩
    · rfl
    · refine (congrArg (strip Γ e t) (zero_mul y)).trans (strip_zero e t)
    · exact (congrArg (plane Γ v) (zero_smul _ z)).trans (plane_zero v)
  · rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, z, rfl⟩
    · rfl
    · exact congrArg (strip Γ e t) (one_mul y)
    · exact congrArg (plane Γ v) (one_smul _ z)
  · rintro s _ ⟨p, rfl⟩
    rfl

/-! ### Examples -/

/-- **The annulus.**  The surface of a loop on the sphere is an open annulus with the loop as
core. -/
theorem exists_homeomorph_sphereLoop : ∃ h : Thickening sphereLoop ≃ₜ AddCircle (1 : ℝ) × ℝ,
    ∀ t, h (spine sphereLoop (edgePoint _ true t)) = (((t : ℝ) : AddCircle (1 : ℝ)), 0) :=
  FatGraph.exists_homeomorph_sphereLoop

/-- **The plane.**  The surface of a point is a plane. -/
theorem exists_homeomorph_point : ∃ h : Thickening (points Unit) ≃ₜ ℂ,
    h (spine _ (vertex _ ())) = 0 := by
  let f : C(Thickening (points Unit), ℂ) := Thickening.lift (.const _ 0) (fun e => e.elim)
    (fun _ => .id ℂ) (fun e => e.elim) (fun e => e.elim) fun _ => rfl
  refine ⟨⟨⟨f, plane (points Unit) ⟨(), fun e => e.elim⟩, fun x => ?_, fun z => rfl⟩, f.continuous,
    continuous_plane _⟩, rfl⟩
  rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, -⟩ | ⟨v, z, rfl⟩
  · rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨e, -⟩
    · exact plane_zero _
    · exact e.elim
  · exact e.elim
  · rfl

/-- **The torus with a hole.**  The complement of two loops that cross on the torus is connected. -/
theorem isPathConnected_torusLoops : IsPathConnected (range (spine torusLoops))ᶜ := by
  have h (e : Fin 4) : strip torusLoops e 0 1 ∉ range (spine torusLoops) := by
    rw [← face_eq_none_iff, face_strip e 0 one_ne_zero]
    exact Option.some_ne_none _
  refine ⟨_, h 0, fun {x} hx => (joinedIn_iff (h 0) hx).2 ?_⟩
  rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, -⟩
  · exact (hx ⟨p, rfl⟩).elim
  · rw [face_strip 0 0 one_ne_zero, face_strip e t fun hy => hx ⟨_, (hy ▸ strip_zero e t).symm⟩,
      faceOf_torusLoops]
  · exact (v.2 0 rfl).elim

end Published2.FatGraph.ThickeningSanity

end
