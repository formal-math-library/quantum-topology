import Canon.Published2.GluingIso
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the isomorphisms of gluings of tetrahedra

Isomorphisms have inverses and composites, and so have the bijections of the vertices, edges and
triangles that they induce.  An isomorphism may exchange tetrahedra or turn the labels of one.
-/

namespace Published2.GluingIso.Sanity

universe u v

open Equiv GluingFlag

variable {τ : Type u} {τ' : Type v} {K : TetrahedralGluing τ} {L : TetrahedralGluing τ'}

/-- There is an isomorphism exactly when the gluings are isomorphic. -/
theorem nonempty_iso : Nonempty (Iso K L) ↔ K.IsIso L :=
  ⟨fun ⟨e⟩ => ⟨e.tetrahedron, e.relabel, fun f => ⟨e.partner_eq f, e.vertexMap_eq f⟩⟩,
    fun ⟨e, π, h⟩ => ⟨⟨e, π, fun f => (h f).1, fun f => (h f).2⟩⟩⟩

/-- The double of a tetrahedron is not isomorphic to the double in which one triangle is turned. -/
theorem isEmpty_iso_twist :
    IsEmpty (Iso Canon.Models.DoubledTetrahedron.doubleGluing TetrahedralGluing.Sanity.twistGluing) :=
  not_nonempty_iff.1 fun h => TetrahedralGluing.Sanity.not_isIso_twistGluing (nonempty_iso.1 h)

section

variable (e : Iso K L)

/-- The vertex of a flag goes to the vertex of the image of the flag. -/
theorem vertexEquiv_cell (t : τ) (σ : Perm (Fin 4)) :
    e.vertexEquiv (GluingFlag.vertexEquiv K (Cell.mk K _ (t, σ))) =
      GluingFlag.vertexEquiv L (Cell.mk L _ (e.tetrahedron t, e.relabel t * σ)) := by
  rw [Iso.vertexEquiv, trans_apply, symm_apply_apply]
  rfl

/-- The vertices go as the relabelling says. -/
theorem vertexEquiv_vertex (t : τ) (a : Fin 4) :
    (e.vertexEquiv ⟨K.vertex t a, (t, a), rfl⟩ : L.space) =
      L.vertex (e.tetrahedron t) (e.relabel t a) := by
  have h0 : swap 0 a 0 = a := swap_apply_left 0 a
  have h := congrArg Subtype.val (vertexEquiv_cell e t (swap 0 a))
  change (e.vertexEquiv ⟨K.vertex t (swap 0 a 0), _⟩ : L.space) =
    L.vertex (e.tetrahedron t) (e.relabel t (swap 0 a 0)) at h
  simpa only [h0] using h

/-- The edges go as the relabelling says. -/
theorem edgeEquiv_edge (t : τ) {a b : Fin 4} (h : a ≠ b) :
    e.edgeEquiv (K.edge t a b h) =
      L.edge (e.tetrahedron t) (e.relabel t a) (e.relabel t b) ((e.relabel t).injective.ne h) := by
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
    revert a b
    decide
  change e.edgeEquiv (GluingFlag.edgeEquiv K (Cell.mk K _ (t, σ))) = _
  rw [Iso.edgeEquiv, trans_apply, symm_apply_apply]
  rfl

/-- The triangles go as the relabelling says. -/
theorem faceEquiv_mk (t : τ) (a : Fin 4) :
    e.faceEquiv (Quot.mk _ (t, a)) = Quot.mk _ (e.tetrahedron t, e.relabel t a) := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin 4), σ 3 = a := ⟨swap 3 a, swap_apply_left 3 a⟩
  change e.faceEquiv (GluingFlag.faceEquiv K (Cell.mk K _ (t, σ))) = _
  rw [Iso.faceEquiv, trans_apply, symm_apply_apply]
  rfl

end

/-- The identity of a gluing. -/
def refl (K : TetrahedralGluing τ) : Iso K K where
  tetrahedron := .refl τ
  relabel _ := 1
  partner_eq _ := rfl
  vertexMap_eq f := by simp

/-- The inverse of an isomorphism. -/
def symm (e : Iso K L) : Iso L K where
  tetrahedron := e.tetrahedron.symm
  relabel t := (e.relabel (e.tetrahedron.symm t))⁻¹
  partner_eq f := by
    obtain ⟨t, a⟩ := f
    obtain ⟨t, rfl⟩ := e.tetrahedron.surjective t
    obtain ⟨a, rfl⟩ := (e.relabel t).surjective a
    simp [e.partner_eq (t, a)]
  vertexMap_eq f := by
    obtain ⟨t, a⟩ := f
    obtain ⟨t, rfl⟩ := e.tetrahedron.surjective t
    obtain ⟨a, rfl⟩ := (e.relabel t).surjective a
    simp [e.partner_eq (t, a), e.vertexMap_eq (t, a), mul_assoc]

/-- The composite of two isomorphisms. -/
def trans {τ'' : Type*} {M : TetrahedralGluing τ''} (e : Iso K L) (e' : Iso L M) : Iso K M where
  tetrahedron := e.tetrahedron.trans e'.tetrahedron
  relabel t := e'.relabel (e.tetrahedron t) * e.relabel t
  partner_eq f := by
    have h := e'.partner_eq (e.tetrahedron f.1, e.relabel f.1 f.2)
    rwa [e.partner_eq f] at h
  vertexMap_eq f := by
    have h := e'.vertexMap_eq (e.tetrahedron f.1, e.relabel f.1 f.2)
    rw [e.partner_eq f, e.vertexMap_eq f] at h
    refine Eq.trans h ?_
    group

/-- Every edge is the edge between two vertices of a tetrahedron. -/
theorem edge_induction {p : K.Edge → Prop} (h : ∀ t a b (hab : a ≠ b), p (K.edge t a b hab))
    (x : K.Edge) : p x := by
  obtain ⟨c, rfl⟩ := (GluingFlag.edgeEquiv K).surjective x
  obtain ⟨F, rfl⟩ := c.exists_mk
  exact h F.1 (F.2 0) (F.2 1) (F.2.injective.ne (by decide))

/-- The identity leaves every vertex, edge and triangle in its place. -/
theorem refl_equiv : (refl K).vertexEquiv = .refl _ ∧ (refl K).edgeEquiv = .refl _ ∧
    (refl K).faceEquiv = .refl _ := by
  refine ⟨Equiv.ext ?_, Equiv.ext (edge_induction fun t a b h => ?_), Equiv.ext ?_⟩
  · rintro ⟨_, ⟨t, a⟩, rfl⟩
    exact Subtype.ext (vertexEquiv_vertex (refl K) t a)
  · exact edgeEquiv_edge (refl K) t h
  · rintro ⟨t, a⟩
    exact faceEquiv_mk (refl K) t a

/-- The composite of two isomorphisms gives the composites of the bijections. -/
theorem trans_equiv {τ'' : Type*} {M : TetrahedralGluing τ''} (e : Iso K L) (e' : Iso L M) :
    (trans e e').vertexEquiv = e.vertexEquiv.trans e'.vertexEquiv ∧
      (trans e e').edgeEquiv = e.edgeEquiv.trans e'.edgeEquiv ∧
      (trans e e').faceEquiv = e.faceEquiv.trans e'.faceEquiv := by
  refine ⟨Equiv.ext ?_, Equiv.ext (edge_induction fun t a b h => ?_), Equiv.ext ?_⟩
  · rintro ⟨_, ⟨t, a⟩, rfl⟩
    have h : e.vertexEquiv ⟨K.vertex t a, (t, a), rfl⟩ =
        ⟨L.vertex (e.tetrahedron t) (e.relabel t a), (_, _), rfl⟩ :=
      Subtype.ext (vertexEquiv_vertex e t a)
    refine Subtype.ext ((vertexEquiv_vertex (trans e e') t a).trans ?_)
    rw [trans_apply, h]
    exact (vertexEquiv_vertex e' _ _).symm
  · rw [trans_apply, edgeEquiv_edge, edgeEquiv_edge, edgeEquiv_edge]
    rfl
  · rintro ⟨t, a⟩
    exact (faceEquiv_mk (trans e e') t a).trans
      ((congrArg e'.faceEquiv (faceEquiv_mk e t a)).trans (faceEquiv_mk e' _ _)).symm

/-- The inverse of an isomorphism gives the inverses of the bijections. -/
theorem symm_equiv (e : Iso K L) : (symm e).vertexEquiv = e.vertexEquiv.symm ∧
    (symm e).edgeEquiv = e.edgeEquiv.symm ∧ (symm e).faceEquiv = e.faceEquiv.symm := by
  have h : trans e (symm e) = refl K := by
    have h1 : (trans e (symm e)).tetrahedron = .refl τ := Equiv.self_trans_symm _
    have h2 : (trans e (symm e)).relabel = fun _ => 1 := funext fun t => by
      change (e.relabel (e.tetrahedron.symm (e.tetrahedron t)))⁻¹ * e.relabel t = 1
      rw [symm_apply_apply, inv_mul_cancel]
    cases h3 : trans e (symm e)
    rw [h3] at h1 h2
    subst h1 h2
    rfl
  have key {α β : Type _} {f : α ≃ β} {g : β ≃ α} (h : f.trans g = .refl α) : g = f.symm :=
    Equiv.ext fun b => by
      obtain ⟨a, rfl⟩ := f.surjective b
      exact (Equiv.congr_fun h a).trans (f.symm_apply_apply a).symm
  obtain ⟨h1, h2, h3⟩ := trans_equiv e (symm e)
  obtain ⟨h1', h2', h3'⟩ := refl_equiv (K := K)
  rw [h] at h1 h2 h3
  exact ⟨key (h1.symm.trans h1'), key (h2.symm.trans h2'), key (h3.symm.trans h3')⟩

/-- The exchange of the two tetrahedra of the double of a tetrahedron. -/
def doubleSwap :
    Iso Canon.Models.DoubledTetrahedron.doubleGluing Canon.Models.DoubledTetrahedron.doubleGluing where
  tetrahedron := Fin.revPerm
  relabel _ := 1
  partner_eq _ := rfl
  vertexMap_eq _ := rfl

/-- It leaves every triangle in its place. -/
theorem faceEquiv_doubleSwap (t : Fin 2) (a : Fin 4) :
    doubleSwap.faceEquiv (Quot.mk _ (t, a)) = Quot.mk _ (t, a) := by
  rw [faceEquiv_mk]
  refine (Quot.sound ?_).symm
  rfl

section Gieseking

open TetrahedralGluing.Sanity (giesekingGluing rotatedGieseking)

/-- An isomorphism from the triangulation of the Gieseking manifold by one tetrahedron to the same
triangulation with three of the four labels turned. -/
def rotation : Iso giesekingGluing rotatedGieseking where
  tetrahedron := .refl _
  relabel _ := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
  partner_eq := by decide
  vertexMap_eq := by decide

/-- The triangle opposite the vertex `0` goes to the triangle opposite the vertex `1`, which is the
other one of the two triangles. -/
theorem faceEquiv_rotation : rotation.faceEquiv (Quot.mk _ ((), 0)) = Quot.mk _ ((), 1) ∧
    (Quot.mk _ ((), 1) : rotatedGieseking.Face) ≠ Quot.mk _ ((), 0) := by
  refine ⟨faceEquiv_mk rotation () 0, fun h => ?_⟩
  have h1 : ∀ f, (f.2 = 1 ∨ f.2 = 2) ↔
      ((rotatedGieseking.partner f).2 = 1 ∨ (rotatedGieseking.partner f).2 = 2) := by decide
  have h2 := congrArg (Quot.lift (fun f : Unit × Fin 4 => f.2 = 1 ∨ f.2 = 2) (by
    rintro f _ rfl
    exact propext (h1 f))) h
  simp at h2

/-- The edge between the vertices `0` and `1` goes to the edge between the vertices `1` and `2`. -/
theorem edgeEquiv_rotation : rotation.edgeEquiv (giesekingGluing.edge () 0 1 (by decide)) =
    rotatedGieseking.edge () 1 2 (by decide) :=
  edgeEquiv_edge rotation () _

end Gieseking

end Published2.GluingIso.Sanity
