/-
Based classes of loops: changes of base point, paths in bands, and paths along a spanning tree.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Logic.Relation

/-!
# Based classes of loops

A loop carried along a path to the base point gives an element of the fundamental group, and so
does a homomorphism from the group of a set at one of its points.  In the plane a path is
determined up to homotopy by its ends, so in an image of the plane.  In a connected graph whose
edges carry paths between points attached to their ends, the vertices can be joined to the base
point so that the edges of a spanning tree become trivial.

## Main statements

* `ConjectureProofs.SymplecticVolume.pathHom`: the homomorphism of a set.
* `ConjectureProofs.SymplecticVolume.planeClass_trans`: paths in an image of the plane compose.
* `ConjectureProofs.SymplecticVolume.exists_treeGauge`: the paths along a spanning tree.
-/

noncomputable section

open CategoryTheory Path.Homotopic

namespace ConjectureProofs.SymplecticVolume

variable {X : Type*} [TopologicalSpace X]

/-- The class at `x₀` of a loop at `x` carried along a path from `x₀`. -/
def basedClass {x₀ x : X} (p : Path.Homotopic.Quotient x₀ x) (γ : Path.Homotopic.Quotient x x) :
    FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath ((p.trans γ).trans p.symm)

/-- The based class of a concatenation. -/
theorem basedClass_trans {x₀ x : X} (p : Path.Homotopic.Quotient x₀ x)
    (γ δ : Path.Homotopic.Quotient x x) :
    basedClass p (γ.trans δ) = basedClass p δ * basedClass p γ := by
  show ((p.trans (γ.trans δ)).trans p.symm : Path.Homotopic.Quotient x₀ x₀) =
    ((p.trans γ).trans p.symm).trans ((p.trans δ).trans p.symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc p.symm p, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A loop moved along a further path. -/
theorem basedClass_conj {x₀ x y : X} (p : Path.Homotopic.Quotient x₀ x)
    (q : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient y y) :
    basedClass p ((q.trans γ).trans q.symm) = basedClass (p.trans q) γ := by
  show ((p.trans ((q.trans γ).trans q.symm)).trans p.symm : Path.Homotopic.Quotient x₀ x₀) =
    ((p.trans q).trans γ).trans (p.trans q).symm
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- The element that carries loops along one path to loops along another. -/
def pathTurn {x₀ x : X} (p q : Path.Homotopic.Quotient x₀ x) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (p.trans q.symm)

/-- A loop along one path as a conjugate of the loop along another. -/
theorem basedClass_eq_conj {x₀ x : X} (p q : Path.Homotopic.Quotient x₀ x)
    (γ : Path.Homotopic.Quotient x x) :
    basedClass q γ = pathTurn p q * basedClass p γ * (pathTurn p q)⁻¹ := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  show ((_ : Path.Homotopic.Quotient x₀ x₀) = _)
  simp only [basedClass, pathTurn, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm,
    Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm
      (Path.Homotopic.Quotient.mk p),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable {A : Set X}

/-- The inclusion of a set as a map. -/
def inclusionMap (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The class in the space of a path in a set. -/
def inclClass {x y : A} (q : Path.Homotopic.Quotient x y) :
    Path.Homotopic.Quotient (x : X) (y : X) :=
  Path.Homotopic.Quotient.map q (inclusionMap A)

/-- Inclusion respects concatenation. -/
theorem inclClass_trans {x y z : A} (q : Path.Homotopic.Quotient x y)
    (r : Path.Homotopic.Quotient y z) :
    inclClass (q.trans r) = (inclClass q).trans (inclClass r) := by
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  induction r using Path.Homotopic.Quotient.ind with | mk r =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans q r (inclusionMap A).continuous)

/-- Inclusion respects reversal. -/
theorem inclClass_symm {x y : A} (q : Path.Homotopic.Quotient x y) :
    inclClass q.symm = (inclClass q).symm := by
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  rfl

/-- The homomorphism from the group of a set at a point reached by a path from the base point. -/
def pathHom {x₀ : X} {x : A} (p : Path.Homotopic.Quotient x₀ (x : X)) :
    FundamentalGroup A x →* FundamentalGroup X x₀ :=
  MonoidHom.mk' (fun γ => basedClass p (inclClass γ)) fun γ δ => by
    rw [FundamentalGroup.mul_def, ← basedClass_trans, ← inclClass_trans]

/-- The image of a loop of the set carried along a path in the set. -/
theorem pathHom_basedClass {x₀ : X} {x y : A} (p : Path.Homotopic.Quotient x₀ (x : X))
    (q : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient y y) :
    pathHom p (basedClass q γ) = basedClass (p.trans (inclClass q)) (inclClass γ) := by
  show basedClass p (inclClass ((q.trans γ).trans q.symm)) = _
  rw [inclClass_trans, inclClass_trans, inclClass_symm, basedClass_conj]

section Plane

variable (f : C(ℝ × ℝ, X))

/-- The class of the image of the segment between two points of the plane. -/
def planeClass (a b : ℝ × ℝ) : Path.Homotopic.Quotient (f a) (f b) :=
  (Path.Homotopic.Quotient.mk (Path.segment a b)).map f

/-- In an image of the plane a path has the class of the segment between its ends. -/
theorem planeClass_eq {a b : ℝ × ℝ} (P : Path a b) :
    planeClass f a b = Path.Homotopic.Quotient.mk (P.map f.continuous) := by
  have : SimplyConnectedSpace (ℝ × ℝ) := inferInstance
  exact congrArg (Path.Homotopic.Quotient.map · f)
    (Subsingleton.elim (Path.Homotopic.Quotient.mk (Path.segment a b)) (.mk P))

/-- Paths in an image of the plane compose. -/
theorem planeClass_trans (a b c : ℝ × ℝ) :
    (planeClass f a b).trans (planeClass f b c) = planeClass f a c := by
  rw [planeClass_eq f ((Path.segment a b).trans (Path.segment b c)), Path.map_trans,
    Path.Homotopic.Quotient.mk_trans]
  rfl

/-- The constant path in an image of the plane. -/
@[simp] theorem planeClass_self (a : ℝ × ℝ) :
    planeClass f a a = Path.Homotopic.Quotient.refl (f a) := by
  rw [planeClass_eq f (Path.refl a)]
  exact congrArg Path.Homotopic.Quotient.mk (by ext; rfl)

end Plane

section Tree

/-- **Paths along a spanning tree.**  Over a connected graph, its vertices carrying points and its
ends carrying paths from them to the points of the edges, the vertices can be joined to the base
point so that the two ways to the point of each tree edge agree. -/
theorem exists_treeGauge {V E : Type*} (l rt : E → V)
    (hconn : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w)
    {x₀ : X} (pt : V → X) (ep : E → X)
    (ρl : ∀ e, Path.Homotopic.Quotient (pt (l e)) (ep e))
    (ρr : ∀ e, Path.Homotopic.Quotient (pt (rt e)) (ep e))
    (root : V) (α₀ : Path.Homotopic.Quotient x₀ (pt root)) :
    ∃ (α : ∀ v, Path.Homotopic.Quotient x₀ (pt v)) (d : V → ℕ) (par : ∀ v, v ≠ root → E),
      α root = α₀ ∧ ∀ v (hv : v ≠ root),
        (α (l (par v hv))).trans (ρl (par v hv)) = (α (rt (par v hv))).trans (ρr (par v hv)) ∧
          ((l (par v hv) = v ∧ d (rt (par v hv)) < d v) ∨
            (rt (par v hv) = v ∧ d (l (par v hv)) < d v)) := by
  classical
  let Adj : V → V → Prop := fun v w => ∃ e, (l e = v ∧ rt e = w) ∨ (rt e = v ∧ l e = w)
  let Walk : ℕ → V → Prop := fun k => Nat.rec (motive := fun _ => V → Prop) (fun v => v = root)
    (fun _ W v => W v ∨ ∃ w, W w ∧ Adj v w) k
  have hreach : ∀ v, ∃ k, Walk k v := by
    have key : ∀ a b, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) a b →
        ((∃ k, Walk k a) ↔ ∃ k, Walk k b) := by
      intro a b h
      induction h with
      | rel p q h =>
        obtain ⟨e, hp, hq⟩ := h
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, .inr ⟨p, hk, e, .inr ⟨hq, hp⟩⟩⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, .inr ⟨q, hk, e, .inl ⟨hp, hq⟩⟩⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun v => (key root v (hconn root v)).1 ⟨0, rfl⟩
  let d : V → ℕ := fun v => Nat.find (hreach v)
  have hd : ∀ v, v ≠ root → ∃ e, (l e = v ∧ d (rt e) < d v) ∨ (rt e = v ∧ d (l e) < d v) := by
    intro v hv
    obtain hk | hk := Nat.eq_zero_or_pos (d v)
    · exact absurd (hk ▸ Nat.find_spec (hreach v) : Walk 0 v) hv
    obtain ⟨k, hk'⟩ := Nat.exists_eq_add_one.2 hk
    have hspec : Walk (k + 1) v := hk' ▸ Nat.find_spec (hreach v)
    rcases hspec with h | ⟨w, hw, e, he⟩
    · have : d v ≤ k := Nat.find_le h
      omega
    · have hlt : d w < d v := by
        have : d w ≤ k := Nat.find_le hw
        omega
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, .inl ⟨h1, by rwa [h2]⟩⟩
      · exact ⟨e, .inr ⟨h1, by rwa [h2]⟩⟩
  choose par hpar using hd
  let step : ∀ v, (∀ w, d w < d v → Path.Homotopic.Quotient x₀ (pt w)) →
      Path.Homotopic.Quotient x₀ (pt v) := fun v IH =>
    if hv : v = root then α₀.cast rfl (congrArg pt hv) else
    if hl : l (par v hv) = v ∧ d (rt (par v hv)) < d v then
      (((IH _ hl.2).trans (ρr (par v hv))).trans (ρl (par v hv)).symm).cast rfl
        (congrArg pt hl.1.symm)
    else
      (((IH _ ((hpar v hv).resolve_left hl).2).trans (ρl (par v hv))).trans
        (ρr (par v hv)).symm).cast rfl (congrArg pt ((hpar v hv).resolve_left hl).1.symm)
  have hwf : WellFounded fun w v => d w < d v := InvImage.wf d Nat.lt_wfRel.wf
  let α := hwf.fix step
  have heq : ∀ v, α v = step v fun w _ => α w := fun v => hwf.fix_eq step v
  have hcast : ∀ {u w : V} (h : u = w), α u = (α w).cast rfl (congrArg pt h) := by
    rintro u w rfl
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  refine ⟨α, d, par, ?_, fun v hv => ⟨?_, hpar v hv⟩⟩
  · rw [heq]
    simp [step]
  · by_cases hl : l (par v hv) = v ∧ d (rt (par v hv)) < d v
    · rw [hcast hl.1, heq v]
      simp [step, hv, hl]
    · rw [hcast ((hpar v hv).resolve_left hl).1, heq v]
      simp [step, hv, hl]

end Tree

end ConjectureProofs.SymplecticVolume

end
