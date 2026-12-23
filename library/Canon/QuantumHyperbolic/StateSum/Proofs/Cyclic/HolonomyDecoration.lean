/-
The decoration of the complex of an H-triangulation given by a path holonomy.
-/
import Canon.Lemmas.SpineCalculus.PathCocycle
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.PathHolonomy
import Canon.RelativeModular.Spherical.StateSum.Proofs.ToTetComplex

/-!
# Decorations from path holonomies

A path holonomy and a vector at each point decorate the complex of every H-triangulation of the
space: an edge seen from an end has the value of its straight path from there, and a vertex the
vector of its point. The squared bracket of an edge is the bracket of its path.

## Main definitions and results

* `SpineCalculus.holonomyDecoration`: the decoration.
* `SpineCalculus.sqBracket_holonomyDecoration`: its squared brackets.
* `SpineCalculus.IsFullOn`: no bracket of an edge vanishes.
* `SpineCalculus.isLift_holonomyDecoration`: a coboundary has a lift.
-/

open TuraevViro QuantumHyperbolic
open scoped Manifold unitInterval

noncomputable section

namespace SpineCalculus

section Space

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)

open Classical in
/-- Two names of one edge with the first corner at one point have one path. -/
theorem edgePath_eq_of_edgeOf_eq {t t' : T.Tet} {a b a' b' : Fin 4} (hab : a ≠ b)
    (hab' : a' ≠ b') (he : edgeOf T t a b = edgeOf T t' a' b')
    (hv : cornerPoint hT t a = cornerPoint hT t' a') (s : I) :
    edgePath T hT.1 t a b s = edgePath T hT.1 t' a' b' s := by
  let paths : T.Tet × TetEdge → Set (I → M) := fun p =>
    {x | ∃ c d, c ≠ d ∧ ({c, d} : Finset (Fin 4)) = p.2.1 ∧ ⇑(edgePath T hT.1 p.1 c d) = x}
  have hstep : ∀ p q, T.EdgeStep p q → paths p = paths q := by
    rintro p q ⟨f, h1, h2, h3, h4⟩
    ext x
    constructor
    · rintro ⟨c, d, hcd, hp, rfl⟩
      have hc : c ≠ (T.side (f, false)).2 := ne_of_mem_of_not_mem (by simp [← hp]) h2
      have hd : d ≠ (T.side (f, false)).2 := ne_of_mem_of_not_mem (by simp [← hp]) h2
      refine ⟨T.perm f c, T.perm f d, (T.perm f).injective.ne hcd, ?_, funext fun r => ?_⟩
      · rw [h4, ← hp, Finset.image_insert, Finset.image_singleton]
      · rw [h1, h3]
        exact edgePath_perm hT.1 f hc hd r
    · rintro ⟨c', d', hcd, hq, rfl⟩
      obtain ⟨c, hcp, rfl⟩ := Finset.mem_image.1 (show c' ∈ p.2.1.image (T.perm f) by
        simp [← h4, ← hq])
      obtain ⟨d, hdp, rfl⟩ := Finset.mem_image.1 (show d' ∈ p.2.1.image (T.perm f) by
        simp [← h4, ← hq])
      refine ⟨c, d, fun h => hcd (congrArg _ h), Finset.image_injective (T.perm f).injective ?_,
        funext fun r => ?_⟩
      · rw [← h4, ← hq, Finset.image_insert, Finset.image_singleton]
      · rw [h1, h3]
        exact (edgePath_perm hT.1 f (ne_of_mem_of_not_mem hcp h2)
          (ne_of_mem_of_not_mem hdp h2) r).symm
  rw [edgeOf_eq hab, edgeOf_eq hab'] at he
  have h' : paths (t, ⟨{a, b}, Finset.card_pair hab⟩) =
      paths (t', ⟨{a', b'}, Finset.card_pair hab'⟩) := congrArg (Quot.lift paths hstep) he
  obtain ⟨c, d, hcd, hset, hx⟩ : ⇑(edgePath T hT.1 t' a' b') ∈
      paths (t, ⟨{a, b}, Finset.card_pair hab⟩) := h' ▸ ⟨a', b', hab', rfl, rfl⟩
  have hca : c = a := by
    refine cornerPoint_injective hT t ?_
    have h0 := congrFun hx 0
    rw [Path.source, Path.source] at h0
    exact h0.trans hv.symm
  subst hca
  have hdb : d = b := by
    have hd : d ∈ ({c, b} : Finset (Fin 4)) := by
      change _ = ({c, b} : Finset (Fin 4)) at hset
      simp [← hset]
    simpa [hcd.symm] using hd
  subst hdb
  exact congrFun hx s

end Space

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)
  (P : PathHolonomy M) (u : M → Fin 2 → ℂ)

open Classical in
/-- The value of an edge seen from a point: that of its path from there. -/
def holonomyValue (e : H.tri.Edge) (v : cornerSet H) : PSL2 :=
  if h : ∃ t a b, a ≠ b ∧ edgeOf H.tri t a b = e ∧ cornerVertex H t a = v then
    P.toFun (edgePath H.tri H.quasiRegular.1 h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.choose)
  else 1

/-- The value of an edge seen from a corner, read on any of its names. -/
theorem holonomyValue_edgeOf {t : H.tri.Tet} {a b : Fin 4} (hab : a ≠ b) :
    holonomyValue H P (edgeOf H.tri t a b) (cornerVertex H t a) =
      P.toFun (edgePath H.tri H.quasiRegular.1 t a b) := by
  have h : ∃ t' a' b', a' ≠ b' ∧ edgeOf H.tri t' a' b' = edgeOf H.tri t a b ∧
      cornerVertex H t' a' = cornerVertex H t a := ⟨t, a, b, hab, rfl, rfl⟩
  obtain ⟨hne, he, hv⟩ := h.choose_spec.choose_spec.choose_spec
  rw [holonomyValue, dif_pos h]
  exact P.apply_congr _ _
    (edgePath_eq_of_edgeOf_eq H.quasiRegular hne hab he (congrArg Subtype.val hv))

/-- The path of an edge read backwards is the reversed path. -/
theorem apply_edgePath_swap (t : H.tri.Tet) (a b : Fin 4) :
    P.toFun (edgePath H.tri H.quasiRegular.1 t b a) =
      (P.toFun (edgePath H.tri H.quasiRegular.1 t a b))⁻¹ := by
  rw [← P.apply_symm]
  refine P.apply_congr _ _ fun s => congrArg (H.tri.tetrahedronMap t) (Subtype.ext ?_)
  show (1 - (s : ℝ)) • Pi.single b 1 + (s : ℝ) • Pi.single a 1 =
    (1 - (σ s : ℝ)) • (Pi.single a 1 : Fin 4 → ℝ) + (σ s : ℝ) • Pi.single b 1
  rw [unitInterval.coe_symm_eq, sub_sub_cancel, add_comm]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

/-- The decoration of the complex of an H-triangulation by a holonomy and vectors of the points. -/
def holonomyDecoration : (toTetComplex H hπ).Decoration where
  value := holonomyValue H P
  value_inv e u' v' he := by
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    rw [show (toTetComplex H hπ).ends (edgeOf H.tri t a b) = _ from vertexEnds_edgeOf H hab,
      Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [holonomyValue_edgeOf H P hab, ← edgeOf_swap, holonomyValue_edgeOf H P hab.symm,
        apply_edgePath_swap]
    · rw [holonomyValue_edgeOf H P hab, ← edgeOf_swap, holonomyValue_edgeOf H P hab.symm,
        apply_edgePath_swap H P t a b, inv_inv]
  value_mul t a b c hab hbc hac := by
    have h := fun i j (hij : i ≠ j) => holonomyValue_edgeOf H P (t := t) ((π t).injective.ne hij)
    exact (h a c hac).trans (((P.homotopic (edgePath_homotopic_trans H.tri H.quasiRegular.1 t _
      (π t b) _)).trans (P.trans _ _)).trans (congrArg₂ (· * ·) (h a b hab) (h b c hbc)).symm)
  point v := u v.1

/-- The squared bracket of an edge is the bracket of its path. -/
theorem sqBracket_holonomyDecoration (t : H.tri.Tet) {a b : Fin 4} (hab : a ≠ b) :
    (holonomyDecoration H P u hπ).sqBracket (edgeOf H.tri t a b) =
      P.bracket u (edgePath H.tri H.quasiRegular.1 t a b) := by
  refine ((holonomyDecoration H P u hπ).sqBracket_eq (vertexEnds_edgeOf H hab)).trans ?_
  exact congrArg (fun g => det2 (u (cornerPoint H.quasiRegular t a))
    (moveVec g (u (cornerPoint H.quasiRegular t b))) ^ 2) (holonomyValue_edgeOf H P hab)

/-- For a coboundary the vectors moved by the gauge are a lift. -/
theorem isLift_holonomyDecoration (c : M → PSL2)
    (hc : ∀ {x y : M} (γ : Path x y), P.toFun γ = (c x)⁻¹ * c y) :
    (holonomyDecoration H P u hπ).IsLift fun v => moveVec (c v.1) (u v.1) := by
  intro t a b hab
  refine Eq.trans ?_ (sqBracket_holonomyDecoration H P u hπ t ((π t).injective.ne hab)).symm
  rw [PathHolonomy.bracket, hc, ← mul_one ((c _)⁻¹), sq_det2_moveVec_conj]
  obtain ⟨ε, hε, e⟩ := moveVec_one
    (moveVec (c (corner H.tri H.quasiRegular.1 t (π t b)))
      (u (corner H.tri H.quasiRegular.1 t (π t b))))
  rw [e, ← one_smul ℂ (moveVec (c (corner H.tri H.quasiRegular.1 t (π t a))) _), det2_smul_smul,
    one_mul, mul_pow, hε, one_mul]
  rfl

/-- The holonomy and the vectors give no edge of the H-triangulation the bracket zero. -/
def IsFullOn : Prop :=
  ∀ t a b, a ≠ b → P.bracket u (edgePath H.tri H.quasiRegular.1 t a b) ≠ 0

variable {H P u}

/-- Where no edge has the bracket zero, the decoration is full. -/
theorem isFull_holonomyDecoration (h : IsFullOn H P u) :
    (holonomyDecoration H P u hπ).IsFull := fun e => by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  rw [sqBracket_holonomyDecoration H P u hπ t hab]
  exact h t a b hab

end SpineCalculus

end
