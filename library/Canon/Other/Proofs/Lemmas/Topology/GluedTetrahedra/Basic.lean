import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Glued tetrahedra given by tables

A table lists, for each face of each tetrahedron, the tetrahedron across it and where the four
corners go, as natural numbers that the kernel can compute with; some corners are marked as ideal.
The glued space is the quotient of the closed tetrahedra by the gluings, less the ideal corners.

A map from the closed tetrahedra of one table to the glued space of another respects the gluings
when on each face it either is compatible or is given by a correspondence of corners that commutes
with the gluings. Two maps inverse to one another that respect gluings and ideal corners give a
homeomorphism of the glued spaces.

## Main definitions

* `Canon.GluedTetrahedra.Table`, `Canon.GluedTetrahedra.Space`.

## Main results

* `Canon.GluedTetrahedra.respects_of_faces`
* `Canon.GluedTetrahedra.nonempty_homeomorph_of_maps`
-/

noncomputable section

open Set Topology

namespace Canon.GluedTetrahedra

/-- The corners to which a code sends the four corners. -/
def permOf (c : ℕ) (i : Fin 4) : Fin 4 :=
  ⟨c / 4 ^ i.val % 4, Nat.mod_lt _ (by omega)⟩

/-- The code of a map of the corners. -/
def encode (f : Fin 4 → Fin 4) : ℕ :=
  (f 0).val + 4 * (f 1).val + 16 * (f 2).val + 64 * (f 3).val

/-- A map is recovered from its code. -/
@[simp] theorem permOf_encode (f : Fin 4 → Fin 4) : permOf (encode f) = f := by
  funext i
  ext
  fin_cases i <;> simp [permOf, encode] <;> omega

/-- Codes stay below `256`. -/
theorem encode_lt (f : Fin 4 → Fin 4) : encode f < 256 := by
  simp only [encode]
  omega

/-- The entry of a face: the tetrahedron across it and the code of the map of corners. -/
def entry (u : ℕ) (f : Fin 4 → Fin 4) : ℕ := u * 256 + encode f

/-- One tetrahedron of a table: the entries of its faces, each named by its opposite corner, and
the mask of its ideal corners. -/
structure Cell where
  /-- The face opposite corner `0`. -/
  face₀ : ℕ
  /-- The face opposite corner `1`. -/
  face₁ : ℕ
  /-- The face opposite corner `2`. -/
  face₂ : ℕ
  /-- The face opposite corner `3`. -/
  face₃ : ℕ
  /-- The ideal corners. -/
  ideal : ℕ
deriving DecidableEq, Inhabited

/-- The entry of a face. -/
def Cell.face (X : Cell) : Fin 4 → ℕ
  | 0 => X.face₀
  | 1 => X.face₁
  | 2 => X.face₂
  | 3 => X.face₃

/-- The cell with given entries. -/
def Cell.mk' (f : Fin 4 → ℕ) (m : ℕ) : Cell := ⟨f 0, f 1, f 2, f 3, m⟩

@[simp] theorem Cell.face_mk' (f : Fin 4 → ℕ) (m : ℕ) (a : Fin 4) :
    (Cell.mk' f m).face a = f a := by
  fin_cases a <;> rfl

@[simp] theorem Cell.ideal_mk' (f : Fin 4 → ℕ) (m : ℕ) : (Cell.mk' f m).ideal = m := rfl

/-- A table of tetrahedra. -/
abbrev Table : Type := List Cell

variable (A B : Table)

/-- The tetrahedron across a face. -/
def target (i : ℕ) (a : Fin 4) : ℕ := (A.getD i default).face a / 256

/-- Where the corners go across a face. -/
def across (i : ℕ) (a : Fin 4) : Fin 4 → Fin 4 := permOf ((A.getD i default).face a % 256)

/-- Whether a corner is ideal. -/
def isIdeal (i : ℕ) (a : Fin 4) : Bool := (A.getD i default).ideal.testBit a

theorem target_eq {i : ℕ} {a : Fin 4} {u : ℕ} {f : Fin 4 → Fin 4}
    (h : (A.getD i default).face a = entry u f) : target A i a = u := by
  have := encode_lt f
  rw [target, h, entry]
  omega

theorem across_eq {i : ℕ} {a : Fin 4} {u : ℕ} {f : Fin 4 → Fin 4}
    (h : (A.getD i default).face a = entry u f) : across A i a = f := by
  have := encode_lt f
  rw [across, h, entry, show (u * 256 + encode f) % 256 = encode f by omega, permOf_encode]

/-- A point of one of the closed tetrahedra. -/
abbrev Point : Type := Fin A.length × stdSimplex ℝ (Fin 4)

/-- One gluing: a point of a face and the point with the corresponding weights across it. -/
def Glue (q q' : Point A) : Prop :=
  ∃ a, q.2.1 a = 0 ∧ (q'.1 : ℕ) = target A q.1 a ∧ ∀ b, q'.2.1 (across A q.1 a b) = q.2.1 b

/-- The closed tetrahedra glued. -/
abbrev Closed : Type := Quot (Glue A)

/-- The corner of a closed tetrahedron. -/
def corner (a : Fin 4) : stdSimplex ℝ (Fin 4) := ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩

/-- The classes of the ideal corners. -/
def idealSet : Set (Closed A) :=
  {x | ∃ (i : Fin A.length) (a : Fin 4), isIdeal A i a ∧ x = Quot.mk _ (i, corner a)}

/-- The glued space: the glued tetrahedra less the ideal corners. -/
abbrev Space : Type := ↥(idealSet A)ᶜ

variable {A B}

/-- A map respects the gluings of a table. -/
def Respects {α : Type*} (F : Point A → α) : Prop := ∀ q q', Glue A q q' → F q = F q'

/-- On the face `a` of `n` the map sends a point to the one with corners moved by `p` in the
tetrahedron `s`. -/
def IsFaceMap (F : Point A → Closed B) (n : ℕ) (a : Fin 4) (s : ℕ) (p : Fin 4 → Fin 4) : Prop :=
  ∀ q : Point A, (q.1 : ℕ) = n → q.2.1 a = 0 → ∃ q₁ : Point B, (q₁.1 : ℕ) = s ∧
    (∀ b, q₁.2.1 (p b) = q.2.1 b) ∧ F q = Quot.mk _ q₁

/-- A map respects the gluings if on each face it is compatible or given by correspondences of
corners that commute with the gluings. -/
theorem respects_of_faces {F : Point A → Closed B}
    (h : ∀ (n : Fin A.length) (a : Fin 4), target A n a < A.length →
      (∀ q q', q.1 = n → q.2.1 a = 0 → (q'.1 : ℕ) = target A n a →
        (∀ b, q'.2.1 (across A n a b) = q.2.1 b) → F q = F q') ∨
      ∃ s p a' p', IsFaceMap F n a s p ∧ Function.Surjective p ∧ across A n a a = a' ∧
        IsFaceMap F (target A n a) a' (target B s (p a)) p' ∧
        ∀ b, p' (across A n a b) = across B s (p a) (p b)) :
    Respects F := by
  rintro q q' ⟨a, ha, hn, hw⟩
  rcases h q.1 a (hn ▸ q'.1.isLt) with hc | ⟨s, p, a', p', hF, hp, ha', hF', hcomm⟩
  · exact hc q q' rfl ha hn hw
  obtain ⟨q₁, hs, hq₁, e⟩ := hF q rfl ha
  obtain ⟨q₁', hs', hq₁', e'⟩ := hF' q' hn (by rw [← ha', hw a, ha])
  rw [e, e']
  refine Quot.sound ⟨p a, by rw [hq₁, ha], by rw [hs', hs], fun c => ?_⟩
  obtain ⟨b, rfl⟩ := hp c
  rw [hs, ← hcomm, hq₁', hw, hq₁]

/-- A map on the points of finitely many tetrahedra is continuous when it is so on each. -/
theorem continuous_of_forall_cell {α : Type*} [TopologicalSpace α] {F : Point A → α}
    (h : ∀ i, Continuous fun w => F (i, w)) : Continuous F :=
  continuous_prod_of_discrete_left.2 h

/-- A map is continuous when it agrees on each set of a finite closed cover with a continuous
map. -/
theorem continuous_of_cases {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
    {f : X → Y} (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) (hcov : ∀ x, ∃ i, x ∈ C i)
    (g : ι → X → Y) (hg : ∀ i, Continuous (g i)) (h : ∀ i, ∀ x ∈ C i, f x = g i x) :
    Continuous f :=
  (locallyFinite_of_finite C).continuous (iUnion_eq_univ_iff.2 hcov) hC
    fun i => (hg i).continuousOn.congr (h i)

/-- Points with the same tetrahedron and weights are equal. -/
theorem Point.ext' {q q' : Point A} (h : (q.1 : ℕ) = q'.1) (hw : ∀ b, q.2.1 b = q'.2.1 b) :
    q = q' :=
  Prod.ext (Fin.ext h) (Subtype.ext (funext hw))

/-- Maps inverse to one another that respect gluings and ideal corners give homeomorphic glued
spaces. -/
theorem nonempty_homeomorph_of_maps (F : Point A → Closed B) (G : Point B → Closed A)
    (hF : Respects F) (hG : Respects G) (hFc : Continuous F) (hGc : Continuous G)
    (hFG : ∀ q, Quot.lift F hF (G q) = Quot.mk _ q) (hGF : ∀ q, Quot.lift G hG (F q) = Quot.mk _ q)
    (hFi : ∀ (i : Fin A.length) a, isIdeal A i a → F (i, corner a) ∈ idealSet B)
    (hGi : ∀ (i : Fin B.length) a, isIdeal B i a → G (i, corner a) ∈ idealSet A) :
    Nonempty (Space A ≃ₜ Space B) := by
  let e : Closed A ≃ₜ Closed B :=
    { toFun := Quot.lift F hF
      invFun := Quot.lift G hG
      left_inv := fun x => Quot.inductionOn x hGF
      right_inv := fun x => Quot.inductionOn x hFG
      continuous_toFun := continuous_quot_lift hF hFc
      continuous_invFun := continuous_quot_lift hG hGc }
  refine ⟨e.subtype fun x => ?_⟩
  simp only [mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨i, a, hi, rfl⟩
    exact hFi i a hi
  · rintro ⟨i, a, hi, hx⟩
    have : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [this, show e x = Quot.lift F hF x from rfl, show Quot.lift F hF x = _ from hx]
    exact hGi i a hi

end Canon.GluedTetrahedra

end
