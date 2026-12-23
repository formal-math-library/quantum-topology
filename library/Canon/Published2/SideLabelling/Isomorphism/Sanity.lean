import Canon.Published2.SideLabelling.Isomorphism
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# Tests of the isomorphisms of triangulations

* The identity, inverses and composites.
* An isomorphism of two ideal triangulations comes from a homeomorphism of the surfaces that carries
  the edges to the edges and the faces to the faces.
* It preserves the edge form, which gives the commutation relations of the Chekhov–Fock algebra.
* Values: a triangle is not isomorphic to its mirror image along the identity of the edges, but it
  is along the exchange of two sides; a triangulated sphere and a triangulated torus are not
  isomorphic.
-/

namespace Published2.SideLabelling.IsomorphismSanity

open Surface

variable {F E F' E' F'' E'' : Type*}

/-- The identity is an isomorphism. -/
theorem isIsomorphism_refl (side : F → Fin 3 → E) : IsIsomorphism side side (Equiv.refl E) :=
  ⟨Equiv.refl F, fun f => ⟨0, fun k => by rw [add_zero]; rfl⟩⟩

/-- Renumbering the sides of each triangle by a rotation gives an isomorphic triangulation with the
same edges. -/
theorem isIsomorphism_rotate (side : F → Fin 3 → E) (r : F → Fin 3) :
    IsIsomorphism side (fun f k => side f (k + r f)) (Equiv.refl E) :=
  ⟨Equiv.refl F, fun f => ⟨-r f, fun k => congrArg (side f) (neg_add_cancel_right k (r f))⟩⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem IsIsomorphism.symm {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} {σ : E ≃ E'}
    (h : IsIsomorphism side side' σ) : IsIsomorphism side' side σ.symm := by
  obtain ⟨φ, h⟩ := h
  refine ⟨φ.symm, fun f => ?_⟩
  obtain ⟨r, hr⟩ := h (φ.symm f)
  rw [Equiv.apply_symm_apply] at hr
  exact ⟨-r, fun k => by rw [Equiv.eq_symm_apply, ← hr, neg_add_cancel_right]⟩

/-- The composite of two isomorphisms is an isomorphism. -/
theorem IsIsomorphism.trans {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'}
    {side'' : F'' → Fin 3 → E''} {σ : E ≃ E'} {τ : E' ≃ E''} (h : IsIsomorphism side side' σ)
    (h' : IsIsomorphism side' side'' τ) : IsIsomorphism side side'' (σ.trans τ) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  refine ⟨φ.trans ψ, fun f => ?_⟩
  obtain ⟨r, hr⟩ := h f
  obtain ⟨r', hr'⟩ := h' (φ f)
  exact ⟨r + r', fun k => by rw [Equiv.trans_apply, Equiv.trans_apply, ← hr, ← hr', add_assoc]⟩

/-! ### Homeomorphisms -/

/-- The map of glued triangles given by a bijection `φ` of the triangles and rotations `r`. -/
def transport {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} (σ : E ≃ E') (φ : F ≃ F')
    (r : F → Fin 3) (h : ∀ f k, side' (φ f) (k + r f) = σ (side f k)) :
    IdealRealization side → IdealRealization side' :=
  Quot.map (Sigma.map φ fun f => DiagonalExchange.turn 0 (r f)) fun p q hpq => by
    obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := hpq
    have e0 : ∀ k r : Fin 3, k + r - r + 0 = k := by decide
    have e1 : ∀ k r : Fin 3, k + r + 1 - r + 0 = k + 1 := by decide
    have e2 : ∀ k r : Fin 3, k + r + 2 - r + 0 = k + 2 := by decide
    refine ⟨k + r p.1, l + r q.1, fun he => hne ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : p.1 = q.1 := φ.injective (congrArg Prod.fst he)
      have h2 : k + r p.1 = l + r q.1 := congrArg Prod.snd he
      rw [h1] at h2
      rw [h1, add_right_cancel h2]
    · exact (h p.1 k).trans ((congrArg σ hs).trans (h q.1 l).symm)
    · exact (congrArg (p.2 : Fin 3 → ℝ) (e2 k (r p.1))).trans hp
    · exact (congrArg (q.2 : Fin 3 → ℝ) (e2 l (r q.1))).trans hq
    · exact (congrArg (q.2 : Fin 3 → ℝ) (e0 l (r q.1))).trans
        (h1.trans (congrArg (p.2 : Fin 3 → ℝ) (e1 k (r p.1))).symm)
    · exact (congrArg (q.2 : Fin 3 → ℝ) (e1 l (r q.1))).trans
        (h2.trans (congrArg (p.2 : Fin 3 → ℝ) (e0 k (r p.1))).symm)

/-- Rotations undo each other. -/
theorem transport_transport {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} (σ : E ≃ E')
    (φ : F ≃ F') (r : F → Fin 3) (h : ∀ f k, side' (φ f) (k + r f) = σ (side f k))
    (r' : F' → Fin 3) (h' : ∀ f k, side (φ.symm f) (k + r' f) = σ.symm (side' f k))
    (hr : ∀ f, r f + r' (φ f) = 0) (x : IdealRealization side) :
    transport σ.symm φ.symm r' h' (transport σ φ r h x) = x := by
  induction x using Quot.ind with | mk p =>
  obtain ⟨f, x⟩ := p
  have e (j a b : Fin 3) (hab : a + b = 0) : j - b + 0 - a + 0 = j := by
    rw [add_zero, add_zero, sub_sub, add_comm b a, hab, sub_zero]
  refine congrArg (Quot.mk _) (Sigma.ext (φ.symm_apply_apply f) (heq_of_eq (Subtype.ext ?_)))
  exact funext fun j => congrArg (x : Fin 3 → ℝ) (e j (r f) (r' (φ f)) (hr f))

/-- The map of glued triangles given by an isomorphism of triangulations is continuous. -/
theorem continuous_transport {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} (σ : E ≃ E')
    (φ : F ≃ F') (r : F → Fin 3) (h : ∀ f k, side' (φ f) (k + r f) = σ (side f k)) :
    Continuous (transport σ φ r h) :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    (Continuous.sigma_map fun f => DiagonalExchange.continuous_turn 0 (r f)))

/-- An isomorphism of two ideal triangulations comes from a homeomorphism of the surfaces which
carries each edge to the corresponding edge, and the faces to the faces. -/
theorem exists_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (T : IdealTriangulation S F E) (T' : IdealTriangulation S' F' E') {σ : E ≃ E'}
    (h : IsIsomorphism T.side T'.side σ) : ∃ (g : S ≃ₜ S') (φ : F ≃ F'),
      (∀ e, g '' T.edgeSet e = T'.edgeSet (σ e)) ∧ ∀ f, g '' T.faceSet f = T'.faceSet (φ f) := by
  obtain ⟨φ, h⟩ := h
  choose r h using h
  have h' (f : F') (k : Fin 3) : T.side (φ.symm f) (k + -r (φ.symm f)) = σ.symm (T'.side f k) := by
    rw [Equiv.eq_symm_apply, ← h, neg_add_cancel_right, Equiv.apply_symm_apply]
  let H : IdealRealization T.side ≃ₜ IdealRealization T'.side :=
    { toFun := transport σ φ r h
      invFun := transport σ.symm φ.symm (fun f => -r (φ.symm f)) h'
      left_inv := transport_transport σ φ r h _ h' fun f => by
        rw [Equiv.symm_apply_apply, add_neg_cancel]
      right_inv := transport_transport σ.symm φ.symm _ h' r h fun f => neg_add_cancel _
      continuous_toFun := continuous_transport σ φ r h
      continuous_invFun := continuous_transport σ.symm φ.symm _ h' }
  have hg (f : F) (x : idealTriangle) :
      T'.toHomeomorph (H (T.toHomeomorph.symm (T.faceMap f x))) =
        T'.faceMap (φ f) (DiagonalExchange.turn 0 (r f) x) := by
    rw [IdealTriangulation.faceMap, Homeomorph.symm_apply_apply]
    rfl
  have e2 : ∀ k r : Fin 3, k + r + 2 - r + 0 = k + 2 := by decide
  refine ⟨T.toHomeomorph.symm.trans (H.trans T'.toHomeomorph), φ, fun e => ?_, fun f => ?_⟩
  · ext s
    constructor
    · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
      exact ⟨φ f, k + r f, DiagonalExchange.turn 0 (r f) x, h f k,
        (congrArg (x : Fin 3 → ℝ) (e2 k (r f))).trans hx, (hg f x).symm⟩
    · rintro ⟨f, k, x, hs, hx, rfl⟩
      obtain ⟨f, rfl⟩ := φ.surjective f
      refine ⟨_, ⟨f, k - r f, DiagonalExchange.turn (r f) 0 x, σ.injective ?_, ?_, rfl⟩, ?_⟩
      · rw [← h, sub_add_cancel, hs]
      · have e : ∀ k r : Fin 3, k - r + 2 - 0 + r = k + 2 := by decide
        exact (congrArg (x : Fin 3 → ℝ) (e k (r f))).trans hx
      · exact (hg f _).trans (congrArg _ (DiagonalExchange.turn_turn (r f) 0 x))
  · ext s
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (hg f x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨DiagonalExchange.turn (r f) 0 x, rfl⟩,
        (hg f _).trans (congrArg _ (DiagonalExchange.turn_turn (r f) 0 x))⟩

/-! ### The edge form -/

/-- An isomorphism of triangulations preserves the edge form: the edges of isomorphic triangulations
have the same signed adjacencies. -/
theorem edgeForm_eq [Fintype F] [Fintype F'] {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'}
    {σ : E ≃ E'} (h : IsIsomorphism side side' σ) (a b : E' → ℤ) :
    edgeForm side (a ∘ σ) (b ∘ σ) = edgeForm side' a b := by
  obtain ⟨φ, h⟩ := h
  choose r h using h
  rw [← edgeForm_comp, ← edgeForm_equiv side' φ, ← edgeForm_rotate (fun f k => side' (φ f) k) r]
  simp only [h]

/-! ### Values -/

/-- A triangle with the sides `0, 1, 2` is not isomorphic to its mirror image, with the sides
`0, 2, 1`, by an isomorphism that keeps the three edges. -/
theorem not_isIsomorphism_mirror :
    ¬ IsIsomorphism (fun _ : Unit => ![(0 : Fin 3), 1, 2]) (fun _ : Unit => ![(0 : Fin 3), 2, 1])
      (Equiv.refl _) := by
  rintro ⟨φ, h⟩
  obtain ⟨r, hr⟩ := h ()
  have key : ∀ r : Fin 3, ¬ ∀ k : Fin 3, ![(0 : Fin 3), 2, 1] (k + r) = ![(0 : Fin 3), 1, 2] k := by
    decide
  exact key r hr

/-- The exchange of the edges `1` and `2` is an isomorphism of the triangle with its mirror
image. -/
theorem isIsomorphism_mirror :
    IsIsomorphism (fun _ : Unit => ![(0 : Fin 3), 1, 2]) (fun _ : Unit => ![(0 : Fin 3), 2, 1])
      (Equiv.swap 1 2) :=
  ⟨Equiv.refl _, fun ⟨⟩ => ⟨0, by decide⟩⟩

/-- Two triangles glued along all their sides form a torus with one puncture if the sides are in the
same cyclic order in both, and a sphere with three punctures if the orders are opposite. The
triangulations are not isomorphic. -/
theorem not_isIsomorphism_torus_sphere (σ : Fin 3 ≃ Fin 3) :
    ¬ IsIsomorphism (fun (_ : Fin 2) (k : Fin 3) => k) ![![0, 1, 2], ![0, 2, 1]] σ := by
  rintro ⟨φ, h⟩
  obtain ⟨f, hf⟩ := φ.surjective 0
  obtain ⟨g, hg⟩ := φ.surjective 1
  obtain ⟨r, hr⟩ := h f
  obtain ⟨s, hs⟩ := h g
  rw [hf] at hr
  rw [hg] at hs
  have key : ∀ r s : Fin 3, ¬ ∀ k : Fin 3,
      (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3) 0 (k + r) =
        (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3) 1 (k + s) := by decide
  exact key r s fun k => (hr k).trans (hs k).symm

end Published2.SideLabelling.IsomorphismSanity
