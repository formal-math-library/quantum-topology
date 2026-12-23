/-
Presentations without labels whose closed loops are scalars are planar algebras: the example of
Temperley and Lieb, after V. F. R. Jones, Planar algebras I, Example 2.1.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.Isotopy
import Canon.Lemmas.PlanarAlgebra.PresentedAct
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Presentations without labels whose closed loops are scalars

In a general planar algebra presented on the empty set of labels in which the two closed loops
are scalars, the levels of no string and of one string are spanned by the unit.  Indeed a
tangle without labels is a list of cups and caps; removing closed loops, at the price of their
scalars, removing zigzags and exchanging the heights of distant slices brings every such list
to a list of cups above a list of caps (`PlanarAlgebraB.Presentation.exists_reduces_sorted`),
and a list of this form between at most one end point on each edge is empty.  When the two
scalars are not zero and the level of closed networks is not the zero algebra, the presentation
is therefore a planar algebra (`PlanarAlgebraB.Presentation.isPlanar_of_isEmpty`).  The
presentations in question are the planar algebras of Temperley and Lieb of Jones, Example 2.1,
and their quotients.
-/

namespace PlanarAlgebraB

namespace Presentation

universe u v w

variable {K : Type w} {L : ℕ → Type u} {P : ℕ → Type v}

section CommRing

variable [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- A tangle whose image is a scalar may be taken out of any list of slices that holds it, with
straight strings beside it and an unshaded region on its left: the image of the list is the
scalar times the image of the list without the tangle. -/
theorem toFun_ofWord_context (Φ : Presentation K L P incl) {i j k c : ℕ}
    {U V t : List (Slice L)} (hU : Valid false k U c) (hi : i + j ≤ c)
    (hs : shade false i = false) (hV : Valid false c V k) (ht : Valid false j t j) {d : K}
    (hd : Φ.toFun j (MonoidAlgebra.of K _ (TangleB.ofWord t ht)) = algebraMap K (P j) d)
    (h : Valid false k (U ++ t.map (Slice.shift i) ++ V) k) (h' : Valid false k (U ++ V) k) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      d • Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord _ h')) := by
  have hv : Valid (L := Holed L) false k
      (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) k ∧
      holes (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) = [j] := by
    constructor
    · refine hU.map_unholed.append ⟨⟨hi, hs⟩, ?_⟩
      have e : c - j + j = c := by omega
      show Valid false (c - j + j) (V.map Slice.unholed) k
      rw [e]
      exact hV.map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  have hfill : ∀ t' : List (Slice L),
      fill t' (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) =
        U ++ t'.map (Slice.shift i) ++ V := by
    intro t'
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
    rfl
  have hx : Φ.toFun j (MonoidAlgebra.of K _ (TangleB.ofWord t ht) +
      (-d) • MonoidAlgebra.of K _ (1 : TangleB L false j j)) = 0 := by
    rw [map_add, map_smul, hd, map_one, map_one, Algebra.algebraMap_eq_smul_one, neg_smul,
      add_neg_cancel]
  have h0 := Φ.annular j k (AnnularTangle.ofWord _ hv) _ hx
  rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
    ← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply, map_add, map_smul, neg_smul,
    add_neg_eq_zero] at h0
  have e₁ : (AnnularTangle.ofWord _ hv).act (TangleB.ofWord t ht) = TangleB.ofWord _ h :=
    TangleB.ofWord_congr (hfill t) _ _
  have e₂ : (AnnularTangle.ofWord _ hv).act (1 : TangleB L false j j) = TangleB.ofWord _ h' :=
    TangleB.ofWord_congr ((hfill []).trans (by simp)) _ _
  rw [e₁, e₂] at h0
  exact h0

/-- In a presentation whose two closed loops are the scalars `d₁`, in an unshaded region, and
`d₂`, in a shaded one, a closed loop may be taken out of any list of slices: the image of the
list is the scalar of the loop times the image of the list without the loop. -/
theorem toFun_ofWord_scalarLoop (Φ : Presentation K L P incl) {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) = algebraMap K (P 1) d₂)
    {n q : ℕ} {U V : List (Slice L)}
    (h : Valid false n (U ++ [Slice.cap q, Slice.cup q] ++ V) n)
    (h' : Valid false n (U ++ V) n) :
    Φ.toFun n (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      (if shade false q then d₂ else d₁) •
        Φ.toFun n (MonoidAlgebra.of K _ (TangleB.ofWord _ h')) := by
  obtain ⟨c', hUl, hV⟩ := h.of_append
  obtain ⟨c, hU, hl⟩ := hUl.of_append
  obtain ⟨hq, -, hc⟩ := hl
  have hq' : q ≤ c := hq
  have hc' : c - 0 + 2 - 2 + 0 = c' := hc
  obtain rfl : c = c' := by omega
  cases hs : shade false q with
  | false =>
    exact toFun_ofWord_context Φ (i := q) (j := 0) (t := [Slice.cap 0, Slice.cup 0]) hU hq' hs
      hV ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩ h₁ h h'
  | true =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
      cases q with
      | zero => cases hs
      | succ q' => exact ⟨q', rfl⟩
    have hs' : shade false q' = false := by
      have e : (!shade false q') = true := hs
      simpa using e
    exact toFun_ofWord_context Φ (i := q') (j := 1) (t := [Slice.cap 1, Slice.cup 1]) hU hq'
      hs' hV ⟨Nat.le_refl 1, Nat.le_refl 3, rfl⟩ h₂ h h'

/-- `Reduces Φ l l'`: wherever the list of slices `l` stands inside a valid list of slices, the
list `l'` may stand in its place, and the image of the first list under `Φ` is a fixed scalar
times the image of the second. -/
def Reduces (Φ : Presentation K L P incl) (l l' : List (Slice L)) : Prop :=
  ∃ c : K, ∀ (n : ℕ) (U V w w' : List (Slice L)), w = U ++ l ++ V → w' = U ++ l' ++ V →
    ∀ h : Valid false n w n, ∃ h' : Valid false n w' n,
      Φ.toFun n (MonoidAlgebra.of K _ (TangleB.ofWord w h)) =
        c • Φ.toFun n (MonoidAlgebra.of K _ (TangleB.ofWord w' h'))

/-- Every list of slices reduces to itself. -/
theorem Reduces.refl (Φ : Presentation K L P incl) (l : List (Slice L)) : Reduces Φ l l :=
  ⟨1, fun n U V w w' hw hw' h => ⟨hw' ▸ hw ▸ h, by
    subst hw hw'
    rw [one_smul]⟩⟩

/-- Reductions can be composed. -/
theorem Reduces.trans {Φ : Presentation K L P incl} {l l' l'' : List (Slice L)}
    (h : Reduces Φ l l') (h' : Reduces Φ l' l'') : Reduces Φ l l'' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c * c', fun n U V w w'' hw hw'' hv => ?_⟩
  obtain ⟨hv', e⟩ := hc n U V w _ hw rfl hv
  obtain ⟨hv'', e'⟩ := hc' n U V _ w'' rfl hw'' hv'
  exact ⟨hv'', by rw [e, e', smul_smul]⟩

/-- A reduction may be done below a list of slices. -/
theorem Reduces.append_left {Φ : Presentation K L P incl} {l l' : List (Slice L)}
    (h : Reduces Φ l l') (u : List (Slice L)) : Reduces Φ (u ++ l) (u ++ l') := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n U V w w' hw hw' hv =>
    hc n (U ++ u) V w w' (by rw [hw]; simp) (by rw [hw']; simp) hv⟩

/-- A reduction may be done above a list of slices. -/
theorem Reduces.append_right {Φ : Presentation K L P incl} {l l' : List (Slice L)}
    (h : Reduces Φ l l') (v : List (Slice L)) : Reduces Φ (l ++ v) (l' ++ v) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n U V w w' hw hw' hv =>
    hc n U (v ++ V) w w' (by rw [hw]; simp) (by rw [hw']; simp) hv⟩

/-- A list of slices reduces to a list that is isotopic to it inside every valid list. -/
theorem Reduces.of_isotopic (Φ : Presentation K L P incl) {l l' : List (Slice L)}
    (h : ∀ (n : ℕ) (U V : List (Slice L)), Valid false n (U ++ l ++ V) n →
      IsotopicB false n n (U ++ l ++ V) (U ++ l' ++ V)) : Reduces Φ l l' := by
  refine ⟨1, fun n U V w w' hw hw' hv => ?_⟩
  subst hw hw'
  have hi := h n U V hv
  have hv' := hi.valid_iff.1 hv
  exact ⟨hv', by rw [one_smul, hi.ofWord_eq hv hv']⟩

/-- In a presentation whose two closed loops are scalars, a cap above a cup reduces to nothing
when the two share a string, and to a cup above a cap otherwise: a closed loop is a scalar, a
zigzag is removed by an isotopy, and a distant cup exchanges heights with the cap. -/
theorem reduces_cap_cup (Φ : Presentation K L P incl) {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) = algebraMap K (P 1) d₂)
    (q p : ℕ) :
    Reduces Φ [Slice.cap q, Slice.cup p] [] ∨
      ∃ p' q', Reduces Φ [Slice.cap q, Slice.cup p] [Slice.cup p', Slice.cap q'] := by
  rcases Nat.lt_trichotomy p q with hpq | rfl | hpq
  · rcases Nat.lt_or_ge (p + 1) q with hlt | hge
    · -- the cup is far on the left of the cap
      refine Or.inr ⟨p, q - 2, Reduces.of_isotopic Φ fun n U V hv => ?_⟩
      have hex : Exchange (L := L) [Slice.cup p, Slice.cap (q - 2)]
          [Slice.cap q, Slice.cup p] := by
        refine ⟨Slice.cup p, Sum.inl true, q - 2 - p, ?_, ?_⟩
        · show [Slice.cup p, Slice.cap (q - 2)] =
            [Slice.cup p, (p + 0 + (q - 2 - p), Sum.inl true)]
          have e : p + 0 + (q - 2 - p) = q - 2 := by omega
          rw [e]
          rfl
        · show [Slice.cap q, Slice.cup p] = [(p + 2 + (q - 2 - p), Sum.inl true), Slice.cup p]
          have e : p + 2 + (q - 2 - p) = q := by omega
          rw [e]
          rfl
      have hv' : Valid false n (U ++ [Slice.cup p, Slice.cap (q - 2)] ++ V) n := by
        refine hv.context fun c c' hl => ?_
        obtain ⟨hq, -, hc⟩ := hl
        have hq' : q ≤ c := hq
        have hc' : c - 0 + 2 - 2 + 0 = c' := hc
        refine ⟨?_, ?_, ?_⟩
        · show p + 2 ≤ c
          omega
        · show q - 2 ≤ c - 2 + 0
          omega
        · show c - 2 + 0 - 0 + 2 = c'
          omega
      exact Relation.EqvGen.symm _ _ (IsotopicB.of_exchange hex hv')
    · -- a zigzag with the cap on the right
      obtain rfl : q = p + 1 := by omega
      refine Or.inl (Reduces.of_isotopic Φ fun n U V hv => ?_)
      rw [List.append_nil]
      exact IsotopicB.of_snake (l := [Slice.cap (p + 1), Slice.cup p]) ⟨p, Or.inr rfl⟩ hv
  · -- a closed loop
    refine Or.inl ⟨if shade false p then d₂ else d₁, fun n U V w w' hw hw' hv => ?_⟩
    subst hw hw'
    have hv' : Valid false n (U ++ [] ++ V) n := by
      refine hv.context fun c c' hl => ?_
      obtain ⟨-, -, hc⟩ := hl
      have hc' : c - 0 + 2 - 2 + 0 = c' := hc
      show c = c'
      omega
    refine ⟨hv', ?_⟩
    have hv'' : Valid false n (U ++ V) n := by rwa [List.append_nil] at hv'
    rw [toFun_ofWord_scalarLoop Φ h₁ h₂ hv hv'']
    exact congrArg
      (fun T => (if shade false p then d₂ else d₁) • Φ.toFun n (MonoidAlgebra.of K _ T))
      (TangleB.ofWord_congr (by rw [List.append_nil]) _ _)
  · rcases Nat.lt_or_ge (q + 1) p with hlt | hge
    · -- the cup is far on the right of the cap
      refine Or.inr ⟨p - 2, q, Reduces.of_isotopic Φ fun n U V hv => ?_⟩
      have hex : Exchange (L := L) [Slice.cap q, Slice.cup p]
          [Slice.cup (p - 2), Slice.cap q] := by
        refine ⟨Slice.cap q, Sum.inl false, p - q - 2, ?_, ?_⟩
        · show [Slice.cap q, Slice.cup p] = [Slice.cap q, (q + 2 + (p - q - 2), Sum.inl false)]
          have e : q + 2 + (p - q - 2) = p := by omega
          rw [e]
          rfl
        · show [Slice.cup (p - 2), Slice.cap q] =
            [(q + 0 + (p - q - 2), Sum.inl false), Slice.cap q]
          have e : q + 0 + (p - q - 2) = p - 2 := by omega
          rw [e]
          rfl
      exact IsotopicB.of_exchange hex hv
    · -- a zigzag with the cap on the left
      obtain rfl : p = q + 1 := by omega
      refine Or.inl (Reduces.of_isotopic Φ fun n U V hv => ?_)
      rw [List.append_nil]
      exact IsotopicB.of_snake (l := [Slice.cap q, Slice.cup (q + 1)]) ⟨q, Or.inl rfl⟩ hv

/-- In a presentation whose two closed loops are scalars, a cap above a list of cups above a
list of caps reduces to a list of cups above a list of caps. -/
theorem exists_reduces_cap_sorted (Φ : Presentation K L P incl) {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) = algebraMap K (P 1) d₂)
    (b a : List ℕ) (q : ℕ) :
    ∃ a' b' : List ℕ, Reduces Φ (Slice.cap q :: (a.map Slice.cup ++ b.map Slice.cap))
      (a'.map Slice.cup ++ b'.map Slice.cap) := by
  induction a generalizing q with
  | nil => exact ⟨[], q :: b, Reduces.refl Φ _⟩
  | cons p a ih =>
    rcases reduces_cap_cup Φ h₁ h₂ q p with h | ⟨p', q', h⟩
    · exact ⟨a, b, h.append_right (a.map Slice.cup ++ b.map Slice.cap)⟩
    · obtain ⟨a', b', h'⟩ := ih q'
      exact ⟨p' :: a', b', (h.append_right (a.map Slice.cup ++ b.map Slice.cap)).trans
        (h'.append_left [Slice.cup p'])⟩

/-- In a presentation without labels whose two closed loops are scalars, every list of slices
reduces to a list of cups above a list of caps. -/
theorem exists_reduces_sorted [∀ k, IsEmpty (L k)] (Φ : Presentation K L P incl) {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) = algebraMap K (P 1) d₂)
    (l : List (Slice L)) :
    ∃ a b : List ℕ, Reduces Φ l (a.map Slice.cup ++ b.map Slice.cap) := by
  induction l with
  | nil => exact ⟨[], [], Reduces.refl Φ _⟩
  | cons g l ih =>
    obtain ⟨a, b, h⟩ := ih
    rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
    · exact ⟨i :: a, b, h.append_left [Slice.cup i]⟩
    · obtain ⟨a', b', h'⟩ := exists_reduces_cap_sorted Φ h₁ h₂ b a i
      exact ⟨a', b', (h.append_left [Slice.cap i]).trans h'⟩
    · exact isEmptyElim x

/-- A list of caps adds two end points for each cap. -/
theorem eq_add_of_valid_caps {s : Bool} {n m : ℕ} {b : List ℕ}
    (h : Valid (L := L) s n (b.map Slice.cap) m) : m = n + 2 * b.length := by
  induction b generalizing n with
  | nil =>
    have e : n = m := h
    rw [e]
    rfl
  | cons q b ih =>
    have h2 : Valid (L := L) s (n - 0 + 2) (b.map Slice.cap) m := h.2
    have := ih h2
    rw [List.length_cons]
    omega

/-- A list of cups above a list of caps that is valid between at most one end point on each
edge is empty. -/
theorem sorted_eq_nil {s : Bool} {n : ℕ} (hn : n ≤ 1) {a b : List ℕ}
    (h : Valid (L := L) s n (a.map Slice.cup ++ b.map Slice.cap) n) :
    a.map Slice.cup ++ b.map Slice.cap = ([] : List (Slice L)) := by
  cases a with
  | nil =>
    have hb : Valid (L := L) s n (b.map Slice.cap) n := h
    have e := eq_add_of_valid_caps hb
    cases b with
    | nil => rfl
    | cons q b =>
      rw [List.length_cons] at e
      omega
  | cons p a =>
    have hp : p + 2 ≤ n := h.1
    omega

/-- In a presentation without labels whose two closed loops are scalars, the image of every
combination of tangles with at most one string is a scalar multiple of the unit. -/
theorem exists_smul_one_eq_toFun [∀ k, IsEmpty (L k)] (Φ : Presentation K L P incl)
    {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) = algebraMap K (P 1) d₂)
    {n : ℕ} (hn : n ≤ 1) (x : MonoidAlgebra K (TangleB L false n n)) :
    ∃ c : K, c • (1 : P n) = Φ.toFun n x := by
  have key : ∀ T : TangleB L false n n,
      ∃ c : K, c • (1 : P n) = Φ.toFun n (MonoidAlgebra.of K _ T) := by
    intro T
    obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep T
    show ∃ c : K, c • (1 : P n) = Φ.toFun n (MonoidAlgebra.of K _ (TangleB.ofWord w hw))
    obtain ⟨a, b, c, hc⟩ := exists_reduces_sorted Φ h₁ h₂ w
    obtain ⟨hw', e⟩ := hc n [] [] w (a.map Slice.cup ++ b.map Slice.cap) (by simp) (by simp) hw
    have e2 : TangleB.ofWord _ hw' = (1 : TangleB L false n n) :=
      TangleB.ofWord_congr (sorted_eq_nil hn hw') hw' rfl
    exact ⟨c, by rw [e, e2, map_one, map_one]⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [zero_smul, map_zero]⟩
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨c', hc'⟩ := hg
    exact ⟨c + c', by rw [add_smul, hc, hc', map_add]⟩
  | single T r =>
    obtain ⟨c, hc⟩ := key T
    have e1 : MonoidAlgebra.single T r = r • MonoidAlgebra.of K (TangleB L false n n) T := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    exact ⟨r * c, by rw [e1, map_smul, ← hc, mul_smul]⟩

end CommRing

section Field

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Temperley and Lieb (Jones, Example 2.1): a general planar algebra presented on the empty
set of labels in which the closed loop in an unshaded region and the closed loop in a shaded
region are scalars that are not zero is a planar algebra, as soon as its level of closed
networks is not the zero algebra. -/
theorem isPlanar_of_isEmpty [∀ k, IsEmpty (L k)] [Nontrivial (P 0)]
    (Φ : Presentation K L P incl) {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) = algebraMap K (P 1) d₂)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) : Φ.IsPlanar := by
  have h1 : (1 : P 1) ≠ 0 := by
    intro h
    have e : incl 0 1 = incl 0 0 := by rw [map_one, map_zero, h]
    exact one_ne_zero (Φ.incl_injective 0 e)
  have : Nontrivial (P 1) := nontrivial_of_ne _ _ h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine finrank_eq_one (1 : P 0) one_ne_zero fun y => ?_
    obtain ⟨x, rfl⟩ := Φ.surjective 0 y
    exact exists_smul_one_eq_toFun Φ h₁ h₂ (Nat.zero_le 1) x
  · refine finrank_eq_one (1 : Φ.straight 1 1) (fun h => h1 (congrArg Subtype.val h))
      fun y => ?_
    obtain ⟨x, hx⟩ := Φ.surjective 1 (y : P 1)
    obtain ⟨c, hc⟩ := exists_smul_one_eq_toFun Φ h₁ h₂ (Nat.le_refl 1) x
    exact ⟨c, Subtype.ext (hc.trans hx)⟩
  · rw [h₁]
    exact (map_ne_zero _).2 hd₁
  · rw [h₂]
    exact (map_ne_zero _).2 hd₂

end Field

end Presentation

end PlanarAlgebraB
