import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.Links3.Triangulation.CuspedPair
import Canon.Lemmas.Links3.Triangulation.OrientedDouble
import Canon.NormalSurface.Gluing
import Canon.Published3.Triangulation.VertexLink

/-!
# Tests of the link of a vertex
-/

namespace Published3.IsVertexLink

open Canon.Models CombinatorialMapB Equiv

universe u

variable {τ : Type u} {D D' V V' E E' F F' : Type*} [Finite D] [Finite D'] {K : TetrahedralGluing τ}
  {v : K.space} {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- Two links of one vertex are isomorphic. -/
theorem unique (h : IsVertexLink K v M) (h' : IsVertexLink K v M') :
    ∃ φ : D ≃ D', ∀ d, φ (M.rot d) = M'.rot (φ d) ∧ φ (M.flip d) = M'.flip (φ d) := by
  obtain ⟨-, e, he⟩ := h
  obtain ⟨-, e', he'⟩ := h'
  have hd : ∀ d, e' (e'.symm (e d)) = e d := fun d => e'.apply_symm_apply _
  have hflip : ∀ d, e'.symm (e (M.flip d)) = M'.flip (e'.symm (e d)) := fun d => by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (by rw [(he d).2, (he' _).2, hd])
  have hnext : ∀ d, e'.symm (e ((M.rot⁻¹ * M.flip) d)) = (M'.rot⁻¹ * M'.flip) (e'.symm (e d)) :=
    fun d => by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (by rw [(he d).1, (he' _).1, hd])
  refine ⟨e.trans e'.symm, fun d => ⟨?_, hflip d⟩⟩
  have := hnext (M.flip (M.rot d))
  rw [Perm.mul_apply, Perm.mul_apply, M.flip_flip, hflip, M'.flip_flip, Perm.eq_inv_iff_eq] at this
  simpa using this.symm

/-- The triangles of the link are the corners of tetrahedra at the vertex. -/
theorem exists_triangles (h : IsVertexLink K v M) :
    Nonempty (F ≃ {c : τ × Fin 4 // K.vertex c.1 c.2 = v}) := by
  obtain ⟨-, e, he⟩ := h
  let φ : D → {c : τ × Fin 4 // K.vertex c.1 c.2 = v} :=
    fun d => ⟨((e d).1.1, (e d).1.2 0), (e d).2.2⟩
  have hnext : ∀ d, φ ((M.rot⁻¹ * M.flip) d) = φ d := fun d => Subtype.ext (by
    simp only [φ, (he d).1]
    simp [Equiv.swap_apply_of_ne_of_ne])
  have hφ : ∀ d d', M.face d = M.face d' ↔ φ d = φ d' := by
    intro d d'
    rw [M.face_eq_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have : ∀ k : ℤ, φ (((M.rot⁻¹ * M.flip) ^ k) d) = φ d := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hnext, ih]
        | pred k ih =>
          rw [← ih, ← hnext, ← Perm.mul_apply, ← zpow_one_add]
          congr 3
          ring
      exact (this n).symm
    · intro hd
      have ht : (e d).1.1 = (e d').1.1 := congrArg (fun c => c.1.1) hd
      have h0 : (e d).1.2 0 = (e d').1.2 0 := congrArg (fun c => c.1.2) hd
      have key : ∀ κ : Perm (Fin 4), Perm.sign κ = 1 → κ 0 = 0 → κ = 1 ∨
          κ = swap 1 2 * swap 2 3 ∨ κ = swap 1 2 * swap 2 3 * (swap 1 2 * swap 2 3) := by
        decide
      have hn : ∀ d, (e ((M.rot⁻¹ * M.flip) d)).1 =
          ((e d).1.1, (e d).1.2 * (swap 1 2 * swap 2 3)) := fun d => by rw [(he d).1, mul_assoc]
      rcases key ((e d).1.2⁻¹ * (e d').1.2) (by simp [(e d).2.1, (e d').2.1])
        (by simp [← h0]) with h | h | h
      · refine ⟨0, e.injective (Subtype.ext (Prod.ext ht ?_))⟩
        simpa [inv_mul_eq_one] using h
      · refine ⟨1, e.injective (Subtype.ext ?_)⟩
        rw [zpow_one, hn, ← h, mul_inv_cancel_left, ht]
      · refine ⟨2, e.injective (Subtype.ext ?_)⟩
        rw [zpow_two, Perm.mul_apply (M.rot⁻¹ * M.flip), hn, hn, mul_assoc, ← h,
          mul_inv_cancel_left, ht]
  refine ⟨Equiv.ofBijective (fun f => φ (Function.surjInv M.face_surjective f)) ⟨fun f f' hf => ?_,
    fun c => ?_⟩⟩
  · have := (hφ _ _).2 hf
    rwa [Function.surjInv_eq M.face_surjective, Function.surjInv_eq M.face_surjective] at this
  · obtain ⟨π, hπ, h0⟩ : ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = c.1.2 := by
      generalize c.1.2 = a
      revert a
      decide
    refine ⟨M.face (e.symm ⟨(c.1.1, π), hπ, h0 ▸ c.2⟩), ?_⟩
    refine ((hφ _ _).1 (Function.surjInv_eq M.face_surjective _)).trans (Subtype.ext ?_)
    simp [φ, h0]

/-- The vertex-linking normal surface is made of normal triangles that correspond to the faces of
the link. -/
theorem exists_normalTriangles (h : IsVertexLink K v M) {S : Set K.space}
    (hS : K.IsVertexLink v S) :
    ∃ (c : F ≃ {c : τ × Fin 4 // K.vertex c.1 c.2 = v}) (D : F → Set (stdSimplex ℝ (Fin 4))),
      (∀ f, NormalSurface.IsDiscSeparating {(c f).1.2} (D f)) ∧
        ∀ t, K.tetrahedronPart t S = ⋃ f ∈ {f | (c f).1.1 = t}, D f := by
  obtain ⟨c⟩ := h.exists_triangles
  choose D hD hempty _ hpart using hS.2
  refine ⟨c, fun f => D (c f).1.1 (c f).1.2, fun f => hD _ _ (c f).2, fun t => ?_⟩
  rw [hpart]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha⟩
    by_cases hv : K.vertex t a = v
    · refine ⟨c.symm ⟨(t, a), hv⟩, ?_⟩
      simpa using ha
    · simp [hempty t a hv] at ha
  · rintro ⟨f, rfl, hx⟩
    exact ⟨_, hx⟩

/-- The link of a vertex of the doubled tetrahedron consists of two triangles with their boundaries
glued to each other. -/
theorem isVertexLink_double :
    IsVertexLink orientedDouble (orientedDouble.vertex 0 3) thetaSphere.dual := by
  let π : Perm (Fin 4) := swap 0 3 * swap 1 2
  let c : Perm (Fin 4) := swap 1 2 * swap 2 3
  let f : Fin 6 → Fin 2 × Perm (Fin 4) := ![(0, π), (0, π * c * c), (0, π * c),
    (1, swap 0 1 * π * swap 1 2), (1, swap 0 1 * π * swap 1 2 * c),
    (1, swap 0 1 * π * swap 1 2 * c * c)]
  have hf : ∀ x : Fin 2 × Perm (Fin 4), (Perm.sign x.2 = 1 ∧ doubleNames x.1 (x.2 0) = 3) ↔
      ∃ d, f d = x := by
    decide +kernel
  have hv : ∀ x : Fin 2 × Perm (Fin 4), (Perm.sign x.2 = 1 ∧
      orientedDouble.vertex x.1 (x.2 0) = orientedDouble.vertex 0 3) ↔ ∃ d, f d = x := fun x =>
    (and_congr_right fun _ => vertex_orientedDouble_eq_iff _ _ _ _).trans (hf x)
  refine ⟨⟨0, 3, rfl⟩, Equiv.ofBijective (fun d => ⟨f d, (hv _).2 ⟨d, rfl⟩⟩)
    ⟨fun d d' h => ?_, fun x => ?_⟩, fun d => ?_⟩
  · replace h : f d = f d' := congrArg Subtype.val h
    revert d d'
    decide +kernel
  · obtain ⟨d, hd⟩ := (hv x).1 x.2
    exact ⟨d, Subtype.ext hd⟩
  · change f ((thetaSphere.dual.rot⁻¹ * thetaSphere.dual.flip) d) =
        ((f d).1, (f d).2 * swap 1 2 * swap 2 3) ∧ f (thetaSphere.dual.flip d) =
        ((orientedDouble.partner ((f d).1, (f d).2 3)).1,
          orientedDouble.vertexMap ((f d).1, (f d).2 3) * (f d).2 * swap 1 2)
    revert d
    decide +kernel

/-- It is not a torus. -/
theorem not_isVertexLink_torus :
    ¬IsVertexLink orientedDouble (orientedDouble.vertex 0 3) thetaTorus.dual := fun h => by
  obtain ⟨φ, hφ⟩ := h.unique isVertexLink_double
  have h1 : thetaTorus.dual.rot (thetaTorus.dual.rot 0) = 0 := by
    apply φ.injective
    rw [(hφ _).1, (hφ _).1]
    generalize φ 0 = d
    revert d
    decide
  exact absurd h1 (by decide)

/-- The link of the vertex of an ideal triangulation can be a torus: here two tetrahedra give one of
eight triangles.  It is not isomorphic to its mirror image, so the orientation is seen in it. -/
theorem isVertexLink_torus :
    IsVertexLink cuspedPair (cuspedPair.vertex 0 0) cuspTorus := by
  have hf : ∀ x : Fin 2 × Perm (Fin 4), Perm.sign x.2 = 1 ↔ ∃ d, cuspDart d = x := by
    decide +kernel
  have hv : ∀ x : Fin 2 × Perm (Fin 4), (Perm.sign x.2 = 1 ∧
      cuspedPair.vertex x.1 (x.2 0) = cuspedPair.vertex 0 0) ↔ ∃ d, cuspDart d = x := fun x =>
    (and_iff_left (vertex_cuspedPair _ _)).trans (hf x)
  refine ⟨⟨0, 0, rfl⟩, Equiv.ofBijective (fun d => ⟨cuspDart d, (hv _).2 ⟨d, rfl⟩⟩)
    ⟨fun d d' h => ?_, fun x => ?_⟩, fun d => ?_⟩
  · replace h : cuspDart d = cuspDart d' := congrArg Subtype.val h
    revert d d'
    decide +kernel
  · obtain ⟨d, hd⟩ := (hv x).1 x.2
    exact ⟨d, Subtype.ext hd⟩
  · change cuspDart ((cuspTorus.rot⁻¹ * cuspTorus.flip) d) =
        ((cuspDart d).1, (cuspDart d).2 * swap 1 2 * swap 2 3) ∧ cuspDart (cuspTorus.flip d) =
        ((cuspedPair.partner ((cuspDart d).1, (cuspDart d).2 3)).1,
          cuspedPair.vertexMap ((cuspDart d).1, (cuspDart d).2 3) * (cuspDart d).2 * swap 1 2)
    revert d
    decide +kernel

end Published3.IsVertexLink
