/-
Tests for `Canon.Published3.PolyhedralGluing.Vertex`: the vertices of a gluing of polyhedra.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.Vertex
import Canon.Lemmas.Links3.PolyhedralGluing.VertexOf
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Tests for the vertices of a gluing of polyhedra

* For polyhedra with no glued faces they are the vertices of the combinatorial map of the surfaces.
* For the gluings of `TuraevViro.CellGluing` they are the vertices of the glued space there.
* The vertices of the lens space `L(n, k)` are the classes of `ℤ / n` modulo the multiples of `k`.
-/

namespace Published3.PolyhedralGluing.Sanity

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- Property. Every vertex is the start of a dart. -/
theorem vertexOf_surjective : Function.Surjective G.vertexOf :=
  Quotient.mk_surjective

/-- Property. A quantity on the darts comes from the vertices exactly when it does not change on the
way around a vertex of a polyhedron, nor on the way through a glued face. -/
theorem exists_comp_vertexOf_iff {α : Type} (f : D → α) :
    (∃ g : G.Vertex → α, g ∘ G.vertexOf = f) ↔
      (∀ d, f (G.next (G.flip d)) = f d) ∧ ∀ d, G.glue d ≠ d → f (G.next (G.glue d)) = f d := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun d => congrArg g (vertexOf_next_flip G d),
      fun d h => congrArg g (vertexOf_next_glue G h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Quotient.lift f fun d e h => eq_of_vertexOf_eq G h1 h2 (Quotient.sound h), rfl⟩

/-- Property. Darts that come from each other by turning around a vertex of a polyhedron start at
the same vertex. -/
theorem vertexOf_eq_of_sameCycle {d e : D} (h : (G.next * G.flip).SameCycle d e) :
    G.vertexOf d = G.vertexOf e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih, pow_succ']
    exact (vertexOf_next_flip G _).symm

/-- Comparison. The vertices of polyhedra with no glued faces are those of the combinatorial map of
their surfaces. -/
theorem vertexOf_ofMap_eq_iff {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)
    (d e : D) :
    (ofMap M).vertexOf d = (ofMap M).vertexOf e ↔ M.vert d = M.vert e := by
  have h : (ofMap M).next * (ofMap M).flip = M.rot⁻¹ :=
    Equiv.ext fun d => congrArg M.rot.symm (M.flip_flip d)
  refine ⟨fun h1 => eq_of_vertexOf_eq (ofMap M) (fun d => ?_) (fun d h => absurd rfl h) h1,
    fun h1 => vertexOf_eq_of_sameCycle _ ?_⟩
  · exact (M.vert_eq_iff _ _).2 ⟨1, (congrArg M.rot (congrArg (· d) h :)).trans
      (M.rot.apply_symm_apply d)⟩
  · rw [h, Equiv.Perm.sameCycle_inv]
    exact (M.vert_eq_iff _ _).1 h1

/-- Comparison. For gluings of cells in the sense of `TuraevViro.CellGluing` the vertices are those
of the glued space defined there. -/
theorem vertexOf_ofCellGluing_eq_iff (K : TuraevViro.CellGluing) (d e : Σ p, K.Dart p) :
    (ofCellGluing K).vertexOf d = (ofCellGluing K).vertexOf e ↔ K.vertexOf d = K.vertexOf e := by
  have hvert (d : Σ p, K.Dart p) :
      (K.sphere d.1).vert ((K.sphere d.1).rot⁻¹ d.2) = (K.sphere d.1).vert d.2 :=
    ((K.sphere d.1).vert_eq_iff _ _).2 ⟨1, (K.sphere d.1).rot.apply_symm_apply d.2⟩
  constructor
  · refine fun h => eq_of_vertexOf_eq (ofCellGluing K) (fun d => ?_) (fun d hd => ?_) h
    · have h1 := congrArg (fun x => (K.sphere d.1).vert ((K.sphere d.1).rot⁻¹ x))
        ((K.sphere d.1).flip_flip d.2)
      exact congrArg (Quot.mk K.SameVertex) (Sigma.ext rfl (heq_of_eq (h1.trans (hvert d))))
    · have h1 : K.vertexOf d = K.vertexOf (K.flip (K.glue d)) := Quot.sound ⟨d, hd, rfl, rfl⟩
      rw [h1]
      exact congrArg (Quot.mk K.SameVertex)
        (Sigma.ext rfl (heq_of_eq (hvert (K.flip (K.glue d)))))
  · have hrot (d : Σ p, K.Dart p) : (ofCellGluing K).vertexOf ⟨d.1, (K.sphere d.1).rot⁻¹ d.2⟩ =
        (ofCellGluing K).vertexOf d := by
      rw [← vertexOf_next_flip (ofCellGluing K) d]
      exact congrArg (fun x => (ofCellGluing K).vertexOf ⟨d.1, (K.sphere d.1).rot⁻¹ x⟩)
        ((K.sphere d.1).flip_flip d.2).symm
    have hsame : ∀ d e : Σ p, K.Dart p, (⟨d.1, (K.sphere d.1).vert d.2⟩ : Σ p, K.Vertex p) =
        ⟨e.1, (K.sphere e.1).vert e.2⟩ →
          (ofCellGluing K).vertexOf d = (ofCellGluing K).vertexOf e := by
      rintro ⟨p, x⟩ ⟨q, y⟩ h
      obtain rfl : p = q := congrArg Sigma.fst h
      obtain ⟨n, rfl⟩ := (((K.sphere p).vert_eq_iff _ _).1
        (eq_of_heq (Sigma.mk.inj h).2)).exists_nat_pow_eq
      clear h
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [ih, ← hrot ⟨p, ((K.sphere p).rot ^ (n + 1)) x⟩, pow_succ']
        exact congrArg (fun z => (ofCellGluing K).vertexOf ⟨p, z⟩)
          ((K.sphere p).rot.symm_apply_apply _).symm
    have hglue (x : Σ p, K.Dart p) (hx : K.glue x ≠ x) :
        (ofCellGluing K).vertexOf (K.flip (K.glue x)) = (ofCellGluing K).vertexOf x := by
      rw [← vertexOf_next_glue (ofCellGluing K) hx,
        ← vertexOf_next_flip (ofCellGluing K) (K.flip (K.glue x))]
      exact congrArg (fun y => (ofCellGluing K).vertexOf ((ofCellGluing K).next y))
        ((ofCellGluing K).flip_flip (K.glue x))
    have key : ∀ v w, Relation.EqvGen K.SameVertex v w → ∀ d e : Σ p, K.Dart p,
        v = ⟨d.1, (K.sphere d.1).vert d.2⟩ → w = ⟨e.1, (K.sphere e.1).vert e.2⟩ →
        (ofCellGluing K).vertexOf d = (ofCellGluing K).vertexOf e := by
      intro v w h
      induction h with
      | rel v w h =>
        obtain ⟨x, hx, rfl, rfl⟩ := h
        exact fun d e hd he => (hsame _ _ hd).symm.trans ((hglue x hx).symm.trans (hsame _ _ he))
      | refl v => exact fun d e hd he => hsame _ _ (hd.symm.trans he)
      | symm _ _ _ ih => exact fun d e hd he => (ih e d he hd).symm
      | trans _ v _ _ _ ih1 ih2 =>
        obtain ⟨x, hx⟩ := (K.sphere v.1).vert_surjective v.2
        exact fun d e hd he => (ih1 d ⟨v.1, x⟩ hd (Sigma.ext rfl (heq_of_eq hx.symm))).trans
          (ih2 ⟨v.1, x⟩ e (Sigma.ext rfl (heq_of_eq hx.symm)) he)
    exact fun h => key _ _ (Quot.eqvGen_exact h) d e rfl rfl

/-- Value. Two darts of the lens space `L(n, k)` start at one vertex when their places on the
equator differ by a multiple of `k`. -/
theorem vertexOf_lens_eq_iff (n : ℕ) [NeZero n] (k : ZMod n) (d e : ZMod n × Bool) :
    (lens n k).vertexOf d = (lens n k).vertexOf e ↔
      lensStart e - lensStart d ∈ AddSubgroup.zmultiples k := by
  constructor
  · intro h
    have h1 := eq_of_vertexOf_eq (lens n k)
      (f := fun d => (lensStart d : ZMod n ⧸ AddSubgroup.zmultiples k))
      (fun d => congrArg _ (lensStart_next_flip k d))
      (fun d _ => ((QuotientAddGroup.eq).2 (lensStart_next_glue_mem k d)).symm) h
    rw [QuotientAddGroup.eq, neg_add_eq_sub] at h1
    exact h1
  · rintro ⟨m, hm⟩
    have h1 (d : ZMod n × Bool) :
        (lens n k).vertexOf d = (lens n k).vertexOf (lensStart d, true) := by
      obtain ⟨i, _ | _⟩ := d
      · exact (vertexOf_next_flip (lens n k) (i, false)).symm
      · rfl
    have h2 (i : ZMod n) :
        (lens n k).vertexOf (i + k, true) = (lens n k).vertexOf (i, true) := by
      rw [← vertexOf_next_glue (lens n k) (d := (i, true)) (by simp [lens]), h1 ((lens n k).next _)]
      congr 2
      simp [lens, lensStart]
    have h3 (m : ℤ) (i : ZMod n) :
        (lens n k).vertexOf (i + m • k, true) = (lens n k).vertexOf (i, true) := by
      induction m with
      | zero => simp
      | succ m ih => rw [add_smul, one_smul, ← add_assoc, h2, ih]
      | pred m ih => rw [← ih, ← h2, sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel]
    have hm' : m • k = lensStart e - lensStart d := hm
    rw [h1 d, h1 e, ← h3 m (lensStart d), hm', add_sub_cancel]

end Published3.PolyhedralGluing.Sanity
