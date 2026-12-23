/-
Classes of paths that end at a fixed point and start in a moving point of a subspace, and the
quandle that a family of loops in the subspace puts on them.
-/
import Mathlib.Algebra.Quandle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths with a moving start

For a subset `T` of a space `X` and a point `p` of `X`, the paths of `X` that start at some point
of `T` and end at `p` are identified when they are homotopic through such paths: the start may
move in `T`, the end stays at `p`.

If every point `q` of `T` comes with a loop `m q` in `T` based at `q`, depending continuously on
`q`, the classes form a quandle with `[α] ▷ [β] = [α · β⁻¹ · m (β 0) · β]`.  Mathlib writes the
operation as a left action: `[β] ◃ [α]` is `[α] ▷ [β]`.

## Main definitions

* `MovingStart.Class T p`: the classes of paths.
* `MovingStart.quandle m h₀ h₁`: the quandle structure given by the family of loops `m`.
-/

open unitInterval Quandles

noncomputable section

namespace MovingStart

variable {X : Type*} [TopologicalSpace X]

/-- A path of `X` that starts at some point of `T` and ends at `p`. -/
def Rep (T : Set X) (p : X) : Type _ := {α : C(I, X) // α 0 ∈ T ∧ α 1 = p}

/-- Homotopy through paths that start in `T` and end at `p`. -/
instance setoid (T : Set X) (p : X) : Setoid (Rep T p) where
  r α β := α.1.HomotopicWith β.1 fun f => f 0 ∈ T ∧ f 1 = p
  iseqv := ⟨fun α => .refl α.1 α.2, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The classes of the paths that start in `T` and end at `p`, up to homotopy through such
paths. -/
def Class (T : Set X) (p : X) : Type _ := Quotient (setoid T p)

variable {T : Set X} {p : X}

/-- The class of a path from a point `q` of `T` to `p`. -/
def ofPath (q : T) (a : Path (q : X) p) : Class T p :=
  ⟦⟨a.toContinuousMap, by simp, by simp⟩⟧

/-- The class of a homotopy class, rel end points, of paths from a point `q` of `T` to `p`. -/
def ofQuotient (q : T) : Path.Homotopic.Quotient (q : X) p → Class T p :=
  Quotient.lift (ofPath q) fun a b ⟨F⟩ => Quotient.sound
    ⟨{ F.toHomotopy with
      prop' := fun t => ⟨by
        show F (t, 0) ∈ T
        simp, by
        show F (t, 1) = p
        simp⟩ }⟩

/-- The starting point of a path. -/
def start (α : Rep T p) : T := ⟨α.1 0, α.2.1⟩

/-- The homotopy class rel end points of a path. -/
def toQuotient (α : Rep T p) : Path.Homotopic.Quotient (start α : X) p :=
  .mk ⟨α.1, rfl, α.2.2⟩

/-- Every class comes from a path out of some point of `T`. -/
theorem exists_eq_ofQuotient (x : Class T p) : ∃ q A, ofQuotient q A = x := by
  induction x using Quotient.ind with | _ α => ?_
  exact ⟨start α, toQuotient α, rfl⟩

/-- The two ways round the square: the left and upper sides give the class of the lower and right
sides. -/
theorem trans_eq_trans_of_square {Y : Type*} [TopologicalSpace Y] (H : C(I × I, Y))
    {x y z w : Y} (a : Path x y) (r : Path y w) (g : Path x z) (b : Path z w)
    (ha : ∀ t, a t = H (0, t)) (hr : ∀ t, r t = H (t, 1)) (hg : ∀ t, g t = H (t, 0))
    (hb : ∀ t, b t = H (1, t)) :
    (Path.Homotopic.Quotient.mk a).trans (.mk r) = (Path.Homotopic.Quotient.mk g).trans (.mk b) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain rfl : x = H (0, 0) := a.source.symm.trans (ha 0)
  obtain rfl : y = H (0, 1) := a.target.symm.trans (ha 1)
  obtain rfl : z = H (1, 0) := g.target.symm.trans (hg 1)
  obtain rfl : w = H (1, 1) := b.target.symm.trans (hb 1)
  let a' : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let r' : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let g' : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let b' : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have h : ((a'.trans r').map H.continuous).Homotopic ((g'.trans b').map H.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map H
  rw [Path.map_trans, Path.map_trans] at h
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine Path.Homotopic.Quotient.eq.2 ?_
  convert h using 2 <;> ext t
  exacts [ha t, hr t, hg t, hb t]

/-- Sliding the start along a path `γ` of `T` does not change the class. -/
theorem ofQuotient_slide {q q' : T} (γ : Path q q') (A : Path.Homotopic.Quotient (q' : X) p) :
    ofQuotient q ((Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)).trans A) = ofQuotient q' A := by
  induction A using Path.Homotopic.Quotient.ind with | mk a => ?_
  let c : C(I × I, I) := ⟨fun st => ⟨(st.1 : ℝ) / 2 + st.2 * (1 - (st.1 : ℝ) / 2), by
    obtain ⟨⟨s, hs₀, hs₁⟩, ⟨t, ht₀, ht₁⟩⟩ := st
    constructor <;> nlinarith⟩, by fun_prop⟩
  let P := (γ.map continuous_subtype_val).trans a
  refine Quotient.sound ⟨{
    toFun := fun st => P (c st)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s => ⟨?_, ?_⟩ }⟩
  · show P (c (0, t)) = P t
    congr 1
    ext
    simp [c]
  · show P (c (1, t)) = a t
    simp only [P, Path.trans_apply]
    split_ifs with hle
    · have ht : (t : ℝ) = 0 := by
        have := t.2.1
        simp [c] at hle
        linarith
      obtain rfl : t = 0 := Subtype.ext ht
      have : (⟨2 * (c (1, 0) : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨(c (1, 0)).2.1, hle⟩⟩ : I) = 1 := Subtype.ext (by simp [c])
      rw [this]
      simp
    · congr 1
      ext
      simp [c]
      ring
  · show P (c (s, 0)) ∈ T
    simp only [P, Path.trans_apply]
    have hs : (c (s, 0) : ℝ) ≤ 1 / 2 := by
      have := s.2.2
      simp [c]
      linarith
    rw [dif_pos hs]
    exact (γ _).2
  · show P (c (s, 1)) = p
    have : c (s, 1) = 1 := Subtype.ext (by simp [c])
    rw [this, Path.target]

/-- Two paths in one class differ rel end points by a path of `T` between their starting
points. -/
theorem exists_path_of_equiv {α β : Rep T p} (h : α ≈ β) :
    ∃ γ : Path (start α) (start β),
      toQuotient α = (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)).trans (toQuotient β) := by
  obtain ⟨F⟩ := h
  refine ⟨⟨⟨fun s => ⟨F (s, 0), (F.prop s).1⟩, by fun_prop⟩, Subtype.ext (F.apply_zero 0),
    Subtype.ext (F.apply_one 0)⟩, ?_⟩
  refine Eq.trans ?_ (trans_eq_trans_of_square F.toContinuousMap ⟨α.1, rfl, α.2.2⟩
    (Path.refl p) _ ⟨β.1, rfl, β.2.2⟩ (fun t => (F.apply_zero t).symm)
    (fun t => ((F.prop t).2).symm) (fun t => rfl) fun t => (F.apply_one t).symm)
  exact (Path.Homotopic.Quotient.trans_refl _).symm

/-- The inverse of a composite class is the composite of the inverses. -/
theorem symm_trans_distrib {x y z : X} (A : Path.Homotopic.Quotient x y)
    (B : Path.Homotopic.Quotient y z) : (A.trans B).symm = B.symm.trans A.symm := by
  induction A using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction B using Path.Homotopic.Quotient.ind with | mk b => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  rfl

variable (m : C(T × I, T)) (h₀ : ∀ q, m (q, 0) = q) (h₁ : ∀ q, m (q, 1) = q)

/-- The loop of the family `m` at the point `q` of `T`. -/
def loop (q : T) : Path q q :=
  ⟨⟨fun t => m (q, t), by fun_prop⟩, h₀ q, h₁ q⟩

/-- The loop at `p` that runs back along a path, once round the loop of `m` at its start, and
along the path again. -/
def lasso (q : T) (A : Path.Homotopic.Quotient (q : X) p) : Path.Homotopic.Quotient p p :=
  A.symm.trans ((Path.Homotopic.Quotient.mk ((loop m h₀ h₁ q).map continuous_subtype_val)).trans A)

/-- The lasso of a slid path is that of the path. -/
theorem lasso_slide {q q' : T} (γ : Path q q') (A : Path.Homotopic.Quotient (q' : X) p) :
    lasso m h₀ h₁ q ((Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)).trans A) =
      lasso m h₀ h₁ q' A := by
  have key : (Path.Homotopic.Quotient.mk ((loop m h₀ h₁ q).map continuous_subtype_val)).trans
        (.mk (γ.map continuous_subtype_val)) =
      (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)).trans
        (.mk ((loop m h₀ h₁ q').map continuous_subtype_val)) :=
    trans_eq_trans_of_square ⟨fun st => (m (γ st.1, st.2) : X), by fun_prop⟩
      ((loop m h₀ h₁ q).map continuous_subtype_val) (γ.map continuous_subtype_val)
      (γ.map continuous_subtype_val) ((loop m h₀ h₁ q').map continuous_subtype_val)
      (fun t => by simp [loop]) (fun t => by simp [h₁]) (fun t => by simp [h₀])
      fun t => by simp [loop]
  simp only [lasso, symm_trans_distrib, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc _ _ A, key, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc _ _
    ((Path.Homotopic.Quotient.mk ((loop m h₀ h₁ q').map continuous_subtype_val)).trans A), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The lasso of a class. -/
def classLasso : Class T p → Path.Homotopic.Quotient p p :=
  Quotient.lift (fun α => lasso m h₀ h₁ (start α) (toQuotient α)) fun α β h => by
    obtain ⟨γ, hγ⟩ := exists_path_of_equiv h
    show lasso m h₀ h₁ (start α) (toQuotient α) = _
    rw [hγ, lasso_slide]

/-- A class followed by a loop at `p`. -/
def followedBy (L : Path.Homotopic.Quotient p p) : Class T p → Class T p :=
  Quotient.lift (fun α => ofQuotient (start α) ((toQuotient α).trans L)) fun α β h => by
    obtain ⟨γ, hγ⟩ := exists_path_of_equiv h
    show ofQuotient (start α) ((toQuotient α).trans L) = _
    rw [hγ, Path.Homotopic.Quotient.trans_assoc, ofQuotient_slide]

/-- A class of paths out of `q` followed by a loop. -/
theorem followedBy_ofQuotient (L : Path.Homotopic.Quotient p p) (q : T)
    (A : Path.Homotopic.Quotient (q : X) p) :
    followedBy L (ofQuotient q A) = ofQuotient q (A.trans L) := by
  induction A using Path.Homotopic.Quotient.ind with | mk a => ?_
  let α : Rep T p := ⟨a.toContinuousMap, by simp, by simp⟩
  have hq : start α = q := Subtype.ext a.source
  show ofQuotient (start α) ((toQuotient α).trans L) = _
  induction L using Path.Homotopic.Quotient.ind with | mk l => ?_
  refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
  simp only [Path.coe_toContinuousMap, Path.trans_apply]
  rfl

/-- The lasso of the class of a path out of `q`. -/
theorem classLasso_ofQuotient (q : T) (A : Path.Homotopic.Quotient (q : X) p) :
    classLasso m h₀ h₁ (ofQuotient q A) = lasso m h₀ h₁ q A := by
  induction A using Path.Homotopic.Quotient.ind with | mk a => ?_
  have key : ∀ (q' : T) (b : Path (q' : X) p), q' = q → (∀ t, b t = a t) →
      lasso m h₀ h₁ q' (Path.Homotopic.Quotient.mk b) =
        lasso m h₀ h₁ q (Path.Homotopic.Quotient.mk a) := by
    rintro q' b rfl hb
    rw [show b = a from Path.ext (funext hb)]
  exact key _ _ (Subtype.ext a.source) fun t => rfl

/-- The quandle of the classes of paths with the operation
`[α] ▷ [β] = [α · β⁻¹ · m (β 0) · β]`; `[β] ◃ [α]` is `[α] ▷ [β]`. -/
@[instance_reducible]
def quandle : Quandle (Class T p) where
  act y x := followedBy (classLasso m h₀ h₁ y) x
  invAct y x := followedBy (classLasso m h₀ h₁ y).symm x
  self_distrib {x y z} := by
    obtain ⟨q, A, rfl⟩ := exists_eq_ofQuotient x
    obtain ⟨r, B, rfl⟩ := exists_eq_ofQuotient y
    obtain ⟨s, C, rfl⟩ := exists_eq_ofQuotient z
    simp only [classLasso_ofQuotient, followedBy_ofQuotient]
    generalize hL : lasso m h₀ h₁ q A = L
    simp only [lasso, symm_trans_distrib, Path.Homotopic.Quotient.trans_assoc]
    conv_rhs => rw [← Path.Homotopic.Quotient.trans_assoc L L.symm, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  left_inv y := fun x => by
    obtain ⟨s, C, rfl⟩ := exists_eq_ofQuotient x
    simp only [followedBy_ofQuotient, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  right_inv y := fun x => by
    obtain ⟨s, C, rfl⟩ := exists_eq_ofQuotient x
    simp only [followedBy_ofQuotient, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  fix {x} := by
    obtain ⟨q, A, rfl⟩ := exists_eq_ofQuotient x
    simp only [classLasso_ofQuotient, followedBy_ofQuotient, lasso]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans, ofQuotient_slide]

end MovingStart
