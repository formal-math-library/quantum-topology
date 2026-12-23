/-
The spin models of V. F. R. Jones as general planar algebras.
-/
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Mathlib.Data.Stream.Init

/-!
# Spin models

Give every shaded region of a tangle a spin from a finite set. A tangle then acts on the functions
of the spins of the shaded regions met from left to right: a state gives a spin to every shaded
region, it is weighted by the labels of the boxes, and one sums over the spins of the regions that
do not reach the top edge. This is the first of the two planar structures that Jones gives to his
spin model, with the functions of one spin as labels of boxes with one string. It is a general
planar algebra whose closed networks with unshaded outer region are scalars, while those with shaded
outer region are all functions of a spin.

The strings right of a tangle go on without end, so that a row of spins is a sequence and adding a
string on the right changes nothing. With one more straight string on the left of everything the
spins sit in the unshaded regions; the presentation is given for any number of such strings.

## Main definitions

* `FurtherTheory.SpinPlanar.op`: the operator of a cup, a cap or a box.
* `FurtherTheory.SpinPlanar.presentation`: the spin model as a presentation.

## Main results

* `FurtherTheory.SpinPlanar.range_value_zero`, `FurtherTheory.SpinPlanar.range_value_one`: the closed
  networks in a region without spin are the scalars, those in a region with a spin the functions of
  this spin.
-/

universe u v

namespace FurtherTheory.SpinPlanar

open PlanarAlgebraB Stream'

variable {K : Type u} [CommRing K] {I : Type v}

/-- The labels of a spin model: every function of one spin labels a box with one string. -/
inductive Weight (K : Type u) (I : Type v) : ℕ → Type (max u v)
  | of (f : I → K) : Weight K I 1

/-- An operator on the functions of sequences of spins, applied behind the first spin. -/
noncomputable def behind :
    Module.End K (Stream' I → K) →ₐ[K] Module.End K (Stream' I → K) where
  toFun F :=
    { toFun := fun Ψ s => F (fun t => Ψ (s.head :: t)) s.tail
      map_add' := fun Ψ Φ => funext fun s => congrFun (map_add F _ _) s.tail
      map_smul' := fun c Ψ => funext fun s => congrFun (map_smul F c _) s.tail }
  map_one' := by
    ext Ψ s
    exact congrArg Ψ (Stream'.eta s)
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext Ψ s
    exact congrArg (fun t => c * Ψ t) (Stream'.eta s)

/-- The value at a sequence of an operator applied behind the first spin. -/
theorem behind_apply (F : Module.End K (Stream' I → K)) (Ψ : Stream' I → K) (s : Stream' I) :
    behind F Ψ s = F (fun t => Ψ (s.head :: t)) s.tail :=
  rfl

/-- An operator keeps the first spin if its value at a sequence depends only on the values at the
sequences with the same first spin. -/
def KeepsHead (F : Module.End K (Stream' I → K)) : Prop :=
  ∀ (Ψ Φ : Stream' I → K) (s : Stream' I),
    (∀ r, Ψ (s.head :: r) = Φ (s.head :: r)) → F Ψ s = F Φ s

/-- An operator applied behind the first spin keeps it. -/
theorem keepsHead_behind (F : Module.End K (Stream' I → K)) : KeepsHead (behind F) :=
  fun Ψ Φ s h => by rw [behind_apply, behind_apply, funext h]

/-- An operator that keeps the first spin commutes with the functions of this spin. -/
theorem KeepsHead.map_mul {F : Module.End K (Stream' I → K)} (hF : KeepsHead F) (f : I → K)
    (Ψ : Stream' I → K) (s : Stream' I) : F (fun r => f r.head * Ψ r) s = f s.head * F Ψ s :=
  (hF (fun r => f r.head * Ψ r) (f s.head • Ψ) s fun _ => rfl).trans
    (congrFun (map_smul _ _ _) s)

/-- An operator applied right of the first `n` strings. For odd `n` the first spin that it meets is
that of the region right of the last of these strings. -/
noncomputable def right : ℕ → Module.End K (Stream' I → K) → Module.End K (Stream' I → K)
  | 0, F | 1, F => F
  | n + 2, F => behind (right n F)

/-- Right of at least one string an operator keeps the first spin, if it does so itself or begins
in a region without spin. -/
theorem keepsHead_right {F : Module.End K (Stream' I → K)} :
    ∀ n : ℕ, (KeepsHead F ∨ Even (n + 1)) → KeepsHead (right (n + 1) F)
  | 0, h => h.resolve_right (by decide)
  | _ + 1, _ => keepsHead_behind _

variable [Fintype I] [DecidableEq I]

/-- The operator of a cup, a cap or a box with `i` strings on its left, from the functions of the
spins below it to those of the spins above it; the regions with an odd number of strings on their
left have spins.

* A cup in a region without spin cuts off a region whose spin is free above it; a cap there closes
  a region, over whose spin one sums.
* A cup in a region with a spin joins two regions, whose spins must agree; a cap there cuts one
  region in two with the same spin.
* A box multiplies by the value of its label at the spin of the region next to its string. -/
noncomputable def op : ℕ → Bool ⊕ Sigma (Weight K I) → Module.End K (Stream' I → K)
  | 0, Sum.inl false =>
    { toFun := fun Ψ s => Ψ s.tail
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | 0, Sum.inl true =>
    { toFun := fun Ψ s => ∑ c, Ψ (c :: s)
      map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ => (Finset.mul_sum _ _ _).symm }
  | 1, Sum.inl false =>
    { toFun := fun Ψ s => (if s.head = s.tail.head then 1 else 0) * Ψ s.tail
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  | 1, Sum.inl true =>
    { toFun := fun Ψ s => Ψ (s.head :: s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | 0, Sum.inr ⟨_, Weight.of f⟩ | 1, Sum.inr ⟨_, Weight.of f⟩ =>
    { toFun := fun Ψ s => f s.head * Ψ s
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  | i + 2, t => behind (op i t)

/-- Two more strings on the left are one more spin. -/
theorem op_add_two (i : ℕ) (t : Bool ⊕ Sigma (Weight K I)) : op (i + 2) t = behind (op i t) := by
  rcases t with (_ | _) | ⟨_, _⟩ <;> rfl

/-- The first zigzag does nothing. -/
theorem op_cap_mul_op_cup_succ :
    ∀ i, (op i (Sum.inl true) * op (i + 1) (Sum.inl false) : Module.End K (Stream' I → K)) = 1
  | 0 => by
    ext Ψ s
    show ∑ c, (if c = s.head then 1 else 0) * Ψ s = Ψ s
    simp
  | 1 => by
    ext Ψ s
    exact congrArg Ψ (Stream'.eta s)
  | i + 2 => by
    rw [op_add_two, show i + 2 + 1 = i + 1 + 2 from rfl, op_add_two, ← map_mul,
      op_cap_mul_op_cup_succ i, map_one]

/-- The second zigzag does nothing. -/
theorem op_cap_succ_mul_op_cup :
    ∀ i, (op (i + 1) (Sum.inl true) * op i (Sum.inl false) : Module.End K (Stream' I → K)) = 1
  | 0 => rfl
  | 1 => by
    ext Ψ s
    show ∑ c, (if s.head = c then 1 else 0) * Ψ (c :: s.tail) = Ψ s
    simp [Stream'.eta]
  | i + 2 => by
    rw [op_add_two, op_add_two, ← map_mul, op_cap_succ_mul_op_cup i, map_one]

/-- A slice right of one string keeps the first spin. -/
theorem keepsHead_op_one : ∀ t : Bool ⊕ Sigma (Weight K I), KeepsHead (op 1 t)
  | Sum.inl false, Ψ, Φ, s, h => by
    show (if s.head = s.tail.head then 1 else 0) * Ψ s.tail =
      (if s.head = s.tail.head then 1 else 0) * Φ s.tail
    by_cases e : s.head = s.tail.head
    · rw [← Stream'.eta s.tail, ← e, h]
    · rw [if_neg e, zero_mul, zero_mul]
  | Sum.inl true, Ψ, Φ, s, h => h s
  | Sum.inr ⟨_, Weight.of f⟩, Ψ, Φ, s, h => by
    show f s.head * Ψ s = f s.head * Φ s
    rw [← Stream'.eta s, h]

/-- A slice right of `n` strings is one of the first two places, applied right of them. -/
theorem op_eq_right : ∀ (n : ℕ) (t : Bool ⊕ Sigma (Weight K I)), op n t = right n (op (n % 2) t)
  | 0, _ | 1, _ => rfl
  | n + 2, t => by
    rw [op_add_two, op_eq_right n t, show (n + 2) % 2 = n % 2 by omega]
    rfl

/-- A slice and an operator right of it act in either order. -/
theorem op_mul_right {F : Module.End K (Stream' I → K)} :
    ∀ (g : Slice (Weight K I)) (d : ℕ), (KeepsHead F ∨ Even (g.pos + g.bot + d)) →
      op g.1 g.2 * right (g.pos + g.bot + d) F = right (g.pos + g.top + d) F * op g.1 g.2
  | (0, Sum.inl false), d, _ => by
    show op 0 (Sum.inl false) * right (0 + 0 + d) F = right (0 + 2 + d) F * op 0 (Sum.inl false)
    rw [show 0 + 0 + d = d by omega, show 0 + 2 + d = d + 2 by omega]
    rfl
  | (0, Sum.inl true), d, _ => by
    show op 0 (Sum.inl true) * right (0 + 2 + d) F = right (0 + 0 + d) F * op 0 (Sum.inl true)
    rw [show 0 + 0 + d = d by omega, show 0 + 2 + d = d + 2 by omega]
    ext Ψ s
    show ∑ c, right d F (fun r => Ψ (c :: r)) s = right d F (fun r => ∑ c, Ψ (c :: r)) s
    rw [show (fun r => ∑ c, Ψ (c :: r)) = ∑ c, fun r => Ψ (c :: r) by ext; simp, map_sum]
    simp
  | (0, Sum.inr ⟨_, Weight.of f⟩), d, h => by
    change KeepsHead F ∨ Even (0 + 1 + d) at h
    show op 0 _ * right (0 + 1 + d) F = right (0 + 1 + d) F * op 0 _
    rw [show 0 + 1 + d = d + 1 by omega] at h ⊢
    ext Ψ s
    exact ((keepsHead_right d h).map_mul f Ψ s).symm
  | (1, Sum.inl false), d, h => by
    change KeepsHead F ∨ Even (1 + 0 + d) at h
    show op 1 (Sum.inl false) * right (1 + 0 + d) F = right (1 + 2 + d) F * op 1 (Sum.inl false)
    rw [show 1 + 0 + d = d + 1 by omega] at h ⊢
    rw [show 1 + 2 + d = d + 1 + 2 by omega]
    ext Ψ s
    exact ((keepsHead_right d h).map_mul (fun c => if s.head = c then 1 else 0) Ψ s.tail).symm
  | (1, Sum.inl true), d, h => by
    change KeepsHead F ∨ Even (1 + 2 + d) at h
    show op 1 (Sum.inl true) * right (1 + 2 + d) F = right (1 + 0 + d) F * op 1 (Sum.inl true)
    rw [show 1 + 2 + d = d + 1 + 2 by omega] at h ⊢
    rw [show 1 + 0 + d = d + 1 by omega]
    ext Ψ s
    exact keepsHead_right d (h.imp_right fun h => by simpa [Nat.even_add_one] using h)
      (fun r => Ψ (s.head :: r)) (fun r => Ψ (r.head :: r)) s fun _ => rfl
  | (1, Sum.inr ⟨_, Weight.of f⟩), d, _ => by
    show op 1 _ * right (1 + 1 + d) F = right (1 + 1 + d) F * op 1 _
    rw [show 1 + 1 + d = d + 2 by omega]
    ext Ψ s
    exact ((keepsHead_behind _).map_mul f Ψ s).symm
  | (i + 2, t), d, h => by
    have hb : Slice.bot (i + 2, t) = Slice.bot (i, t) := by rcases t with (_ | _) | _ <;> rfl
    have ht : Slice.top (i + 2, t) = Slice.top (i, t) := by rcases t with (_ | _) | _ <;> rfl
    have e : ∀ a : ℕ, i + 2 + a + d = i + a + d + 2 := by omega
    rw [hb] at h
    rw [hb, ht]
    change KeepsHead F ∨ Even (i + 2 + Slice.bot (i, t) + d) at h
    rw [e] at h
    have h := congrArg behind
      (op_mul_right (i, t) d (h.imp_right fun h =>
        (by simpa [Nat.even_add_one] using h : Even (i + Slice.bot (i, t) + d))))
    show op (i + 2) t * right (i + 2 + _ + d) F = right (i + 2 + _ + d) F * op (i + 2) t
    rw [e, e, op_add_two]
    exact h

/-- Two distant slices act in either order. -/
theorem op_mul_op (g : Slice (Weight K I)) (t : Bool ⊕ Sigma (Weight K I)) (d : ℕ) :
    op g.1 g.2 * op (g.pos + g.bot + d) t = op (g.pos + g.top + d) t * op g.1 g.2 := by
  have e : (g.pos + g.top + d) % 2 = (g.pos + g.bot + d) % 2 := by
    have : (g.top + g.bot) % 2 = 0 := by
      rcases g with ⟨_, (_ | _) | ⟨_, ⟨_⟩⟩⟩ <;> simp [Slice.top, Slice.bot]
    omega
  rw [op_eq_right (g.pos + g.bot + d), op_eq_right (g.pos + g.top + d), e]
  refine op_mul_right g d ?_
  rcases Nat.mod_two_eq_zero_or_one (g.pos + g.bot + d) with h | h
  · exact Or.inr (Nat.even_iff.2 h)
  · rw [h]
    exact Or.inl (keepsHead_op_one t)

/-- A full turn of a box does nothing. -/
theorem op_turn (f : I → K) : ∀ i, op i (Sum.inr ⟨1, Weight.of f⟩) =
    op i (Sum.inl true) * (op (i + 1) (Sum.inl true) * (op (i + 2) (Sum.inr ⟨1, Weight.of f⟩) *
      (op (i + 2) (Sum.inl false) * op (i + 1) (Sum.inl false))))
  | 0 => by
    ext Ψ s
    show f s.head * Ψ s = ∑ c, f c * ((if c = s.head then 1 else 0) * Ψ s)
    simp
  | 1 => by
    ext Ψ s
    show f s.head * Ψ s =
      ∑ c, f c * ((if c = s.head then 1 else 0) * Ψ (s.head :: s.tail))
    simp [Stream'.eta]
  | i + 2 => by
    have h := congrArg behind (op_turn f i)
    simp only [map_mul, ← op_add_two] at h
    exact h

/-- A full turn of a box in the other direction does nothing. -/
theorem op_turn' (f : I → K) : ∀ i, op i (Sum.inr ⟨1, Weight.of f⟩) =
    op (i + 1) (Sum.inl true) * (op (i + 2) (Sum.inl true) * (op (i + 2) (Sum.inr ⟨1, Weight.of f⟩) *
      (op (i + 1) (Sum.inl false) * op i (Sum.inl false))))
  | 0 => by
    ext Ψ s
    show f s.head * Ψ s = ∑ c, f c * ((if s.head = c then 1 else 0) * Ψ s)
    simp
  | 1 => by
    ext Ψ s
    show f s.head * Ψ s =
      ∑ c, f c * ((if s.head = c then 1 else 0) * Ψ (c :: s.tail))
    simp [Stream'.eta]
  | i + 2 => by
    have h := congrArg behind (op_turn' f i)
    simp only [map_mul, ← op_add_two] at h
    exact h

/-- The operator of a list of slices read from the top. -/
noncomputable def opWord (w : List (Slice (Weight K I))) : Module.End K (Stream' I → K) :=
  (w.map fun g => op g.1 g.2).prod

/-- The operator of a list of slices above another. -/
theorem opWord_append (w w' : List (Slice (Weight K I))) :
    opWord (w ++ w') = opWord w * opWord w' := by
  rw [opWord, List.map_append, List.prod_append]
  rfl

/-- A list of slices and what an isotopy move makes of it have one operator. -/
theorem opWord_eq_of_step {p : Sigma (Weight K I) → Prop} {w w' : List (Slice (Weight K I))}
    (h : Step p w w') : opWord w = opWord w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  suffices e : opWord l = opWord l' by
    rw [opWord_append, opWord_append, opWord_append, opWord_append, e]
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, ⟨f⟩, -, rfl, rfl | rfl⟩
  · exact op_cap_mul_op_cup_succ i
  · exact op_cap_succ_mul_op_cup i
  · exact op_mul_op g t d
  · exact op_turn f i
  · exact op_turn' f i

/-- Moving a list of slices behind two more strings applies its operator behind one more spin. -/
theorem opWord_map_shift_two (w : List (Slice (Weight K I))) :
    opWord (w.map (Slice.shift 2)) = behind (opWord w) := by
  rw [opWord, opWord, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨i, t⟩
  show op (2 + i) t = behind (op i t)
  rw [Nat.add_comm, op_add_two]

/-- Moving a list of slices behind strings with an unshaded region right of them is a linear
operation on its operator. -/
theorem exists_opWord_map_shift :
    ∀ p : ℕ, shade false p = false →
      ∃ G : Module.End K (Stream' I → K) →ₐ[K] Module.End K (Stream' I → K),
        ∀ w : List (Slice (Weight K I)), opWord (w.map (Slice.shift p)) = G (opWord w)
  | 0, _ => ⟨AlgHom.id K _, fun w => by rw [map_shift_zero]; rfl⟩
  | 1, h => absurd h (by decide)
  | p + 2, h => by
    obtain ⟨G, hG⟩ := exists_opWord_map_shift p ((shade_add_two false p).symm.trans h)
    refine ⟨behind.comp G, fun w => ?_⟩
    rw [AlgHom.comp_apply, ← hG, ← opWord_map_shift_two, List.map_map]
    refine congrArg opWord (List.map_congr_left fun g _ => Prod.ext ?_ rfl)
    show p + 2 + g.1 = 2 + (p + g.1)
    omega

/-- The operator of a list of slices and an operator right of all its strings act in either
order. -/
theorem opWord_mul_right {F : Module.End K (Stream' I → K)} {s : Bool} {a b : ℕ}
    {w : List (Slice (Weight K I))} (h : Valid s a w b) (hF : KeepsHead F ∨ Even a) :
    opWord w * right b F = right a F * opWord w := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := h
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg.pos_add_top_le
    have e : g.pos + g.top + d - g.top + g.bot = g.pos + g.bot + d := by omega
    have hp : Even (g.pos + g.top + d) ↔ Even (g.pos + g.bot + d) := by
      rcases g with ⟨_, (_ | _) | ⟨_, ⟨_⟩⟩⟩ <;> simp [Slice.top, Slice.bot, Nat.even_add]
    rw [e] at hw
    have hF' := hF.imp_right hp.1
    show op g.1 g.2 * opWord w * right b F = _ * (op g.1 g.2 * opWord w)
    rw [mul_assoc, ih hw hF', ← mul_assoc, op_mul_right g d hF', mul_assoc]

/-- A closed network in a region without spin acts by a scalar. -/
theorem exists_opWord_eq_algebraMap [Nonempty I] {s : Bool} {w : List (Slice (Weight K I))}
    (h : Valid s 0 w 0) : ∃ c : K, opWord w = algebraMap K (Module.End K (Stream' I → K)) c := by
  obtain ⟨r⟩ : Nonempty (Stream' I) := ⟨Stream'.const (Classical.arbitrary I)⟩
  refine ⟨opWord w 1 r, LinearMap.ext fun Ψ => ?_⟩
  have e := LinearMap.congr_fun (opWord_mul_right
    (F := (LinearMap.proj r : (Stream' I → K) →ₗ[K] K).smulRight Ψ) h (Or.inr Even.zero)) 1
  refine Eq.trans ?_ e
  exact congrArg (opWord w) (one_smul K Ψ).symm

/-- A network right of one string acts by multiplication with a function of the spin there. -/
theorem exists_opWord_eq_op [Nonempty I] {s : Bool} {w : List (Slice (Weight K I))}
    (h : Valid s 1 w 1) : ∃ f : I → K, opWord w = op 0 (Sum.inr ⟨1, Weight.of f⟩) := by
  obtain ⟨r⟩ : Nonempty (Stream' I) := ⟨Stream'.const (Classical.arbitrary I)⟩
  refine ⟨fun c => opWord w 1 (c :: r), LinearMap.ext fun Ψ => ?_⟩
  let F : Module.End K (Stream' I → K) :=
    { toFun := fun Φ s => Φ (s.head :: r) * Ψ s
      map_add' := fun _ _ => funext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_assoc _ _ _ }
  have hF : KeepsHead F := fun Φ Φ' s h => congrArg (· * Ψ s) (h r)
  have e := LinearMap.congr_fun (opWord_mul_right h (Or.inl hF)) 1
  refine Eq.trans ?_ e
  exact congrArg (opWord w) (funext fun s => (one_mul (Ψ s)).symm)

variable (K I)

/-- The operators of tangles behind `e` straight strings. -/
noncomputable def value (e : ℕ) (s : Bool) (k : ℕ) :
    TangleB (Weight K I) s k k →* Module.End K (Stream' I → K) where
  toFun := Quot.lift (fun w => opWord (w.1.map (Slice.shift e)))
    fun _ _ h => opWord_eq_of_step (h.map_shift e)
  map_one' := rfl
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact (congrArg opWord List.map_append).trans (opWord_append _ _)

/-- The operators of the combinations of tangles with `k` end points on each edge. -/
noncomputable def level (e k : ℕ) : Subalgebra K (Module.End K (Stream' I → K)) :=
  (MonoidAlgebra.lift K _ _ (value K I e false k)).range

/-- A string on the right does not change the operators. -/
theorem level_le (e k : ℕ) : level K I e k ≤ level K I e (k + 1) := by
  rintro _ ⟨y, rfl⟩
  show MonoidAlgebra.lift K _ _ (value K I e false k) y ∈ _
  induction y using MonoidAlgebra.induction_on with
  | of T =>
    rw [MonoidAlgebra.lift_of]
    obtain ⟨w⟩ := T
    exact ⟨MonoidAlgebra.of K _ (TangleB.addStrand (Quot.mk _ w)), MonoidAlgebra.lift_of _ _⟩
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f hf => rw [map_smul]; exact Subalgebra.smul_mem _ hf c

/-- The spin model with spins from `I`, behind `e` straight strings: for `e = 0` the spins sit in
the shaded regions, for `e = 1` in the unshaded ones. -/
noncomputable def presentation (e : ℕ) :
    Presentation K (Weight K I) (fun k => level K I e k)
      fun k => Subalgebra.inclusion (level_le K I e k) where
  toFun k := (MonoidAlgebra.lift K _ _ (value K I e false k)).rangeRestrict
  surjective _ := AlgHom.rangeRestrict_surjective _
  incl_injective k := Subalgebra.inclusion_injective (level_le K I e k)
  map_addStrand k T := by
    refine Subtype.ext ?_
    show MonoidAlgebra.lift K _ _ (value K I e false (k + 1)) (MonoidAlgebra.of K _ T.addStrand) =
      MonoidAlgebra.lift K _ _ (value K I e false k) (MonoidAlgebra.of K _ T)
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    obtain ⟨w⟩ := T
    rfl
  annular j k A x hx := by
    obtain ⟨u, v, p, c, hu, hpj, hp, hv, h⟩ := A.exists_act_eq_context
    obtain ⟨G, hG⟩ := exists_opWord_map_shift (K := K) (I := I) p hp
    have key : ∀ y : MonoidAlgebra K (TangleB (Weight K I) false j j),
        MonoidAlgebra.lift K _ _ (value K I e false k) (MonoidAlgebra.mapDomain A.act y) =
          opWord (u.map (Slice.shift e)) * G (MonoidAlgebra.lift K _ _ (value K I e false j) y) *
            opWord (v.map (Slice.shift e)) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg, mul_add, add_mul]
      | single T r =>
        obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
        obtain ⟨h', e'⟩ := h t ht
        rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
          e', map_smul, mul_smul_comm, smul_mul_assoc]
        refine congrArg (r • ·) ?_
        show opWord ((u ++ t.map (Slice.shift p) ++ v).map (Slice.shift e)) =
          _ * G (opWord (t.map (Slice.shift e))) * _
        have e₁ : (t.map (Slice.shift p)).map (Slice.shift e) =
            (t.map (Slice.shift e)).map (Slice.shift p) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun g _ => Prod.ext (Nat.add_left_comm e p g.1) rfl
        rw [List.map_append, List.map_append, opWord_append, opWord_append, e₁, hG]
    have hx' : MonoidAlgebra.lift K _ _ (value K I e false j) x = 0 := congrArg Subtype.val hx
    refine Subtype.ext ((key x).trans ?_)
    rw [hx', map_zero, mul_zero, zero_mul]
    rfl

/-- A closed network with shaded outer region, put right of a straight string behind `e` strings,
is a closed network behind `e + 1` strings. -/
theorem toFun_addStrandLeft (e : ℕ) (y : MonoidAlgebra K (TangleB (Weight K I) true 0 0)) :
    ((presentation K I e).toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y)).1 =
      MonoidAlgebra.lift K _ _ (value K I (e + 1) true 0) y := by
  show MonoidAlgebra.lift K _ _ (value K I e false 1) _ = _
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    refine congrArg (c • ·) ?_
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    show opWord ((w.map (Slice.shift 1)).map (Slice.shift e)) = opWord (w.map (Slice.shift (e + 1)))
    rw [List.map_map]
    refine congrArg opWord (List.map_congr_left fun g _ => Prod.ext ?_ rfl)
    exact (Nat.add_assoc e 1 g.1).symm

variable {K I} in
/-- A subspace with the operators of all tangles has those of all combinations. -/
theorem lift_mem {s : Bool} {e k : ℕ} {N : Submodule K (Module.End K (Stream' I → K))}
    (h : ∀ T, value K I e s k T ∈ N) (y : MonoidAlgebra K (TangleB (Weight K I) s k k)) :
    MonoidAlgebra.lift K _ _ (value K I e s k) y ∈ N := by
  induction y using MonoidAlgebra.induction_on with
  | of T => rw [MonoidAlgebra.lift_of]; exact h T
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

/-- Multiplication by the functions of the first spin. -/
noncomputable def weight : (I → K) →ₗ[K] Module.End K (Stream' I → K) where
  toFun f := op 0 (Sum.inr ⟨1, Weight.of f⟩)
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _

/-- A function of a spin is determined by the multiplication by it. -/
theorem weight_injective [Nonempty I] : Function.Injective (weight K I) := by
  intro f g h
  funext c
  have e := congrFun (LinearMap.congr_fun h 1) (c :: Stream'.const c)
  exact (mul_one (f c)).symm.trans (e.trans (mul_one (g c)))

/-- In a region without spin the closed networks are scalars. -/
theorem range_value_zero [Nonempty I] (s : Bool) :
    LinearMap.range (MonoidAlgebra.lift K _ _ (value K I 0 s 0)).toLinearMap =
      LinearMap.range (Algebra.linearMap K (Module.End K (Stream' I → K))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    refine lift_mem (fun T => ?_) y
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    obtain ⟨c, hc⟩ := exists_opWord_eq_algebraMap hw
    refine ⟨c, hc.symm.trans ?_⟩
    exact congrArg opWord (map_shift_zero w).symm
  · rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap K _ c, AlgHom.commutes (MonoidAlgebra.lift K _ _ (value K I 0 s 0)) c⟩

/-- Right of one string the closed networks are the functions of the spin there. -/
theorem range_value_one [Nonempty I] (s : Bool) :
    LinearMap.range (MonoidAlgebra.lift K _ _ (value K I 1 s 0)).toLinearMap =
      LinearMap.range (weight K I) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    refine lift_mem (fun T => ?_) y
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    have hw' : Valid (shade (!s) 1) 0 w 0 := by rwa [show shade (!s) 1 = s by cases s <;> rfl]
    obtain ⟨f, hf⟩ := exists_opWord_eq_op (hw'.shift 0)
    exact ⟨f, hf.symm⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨i, h, e⟩ : ∃ i, ∃ _ : Valid s 0 [Slice.cap 0, Slice.box i (Weight.of f), Slice.cup 0] 0,
        opWord ([Slice.cap 0, Slice.box i (Weight.of f), Slice.cup 0].map (Slice.shift 1)) =
          weight K I f := by
      have e : ∀ (Ψ : Stream' I → K) (r : Stream' I),
          f r.head * ((if r.head = r.head then 1 else 0) * Ψ r) = f r.head * Ψ r := by simp
      cases s
      · exact ⟨0, ⟨Nat.le_refl 0, ⟨Nat.le_succ 1, rfl⟩, Nat.le_refl 2, rfl⟩,
          LinearMap.ext fun Ψ => funext fun r => e Ψ r⟩
      · exact ⟨1, ⟨Nat.le_refl 0, ⟨Nat.le_refl 2, rfl⟩, Nat.le_refl 2, rfl⟩,
          LinearMap.ext fun Ψ => funext fun r => e Ψ r⟩
    exact ⟨MonoidAlgebra.of K _ (TangleB.ofWord _ h), (MonoidAlgebra.lift_of _ _).trans e⟩

/-- Right of two strings the closed networks are scalars again. -/
theorem range_value_two [Nonempty I] (s : Bool) :
    LinearMap.range (MonoidAlgebra.lift K _ _ (value K I 2 s 0)).toLinearMap =
      LinearMap.range (Algebra.linearMap K (Module.End K (Stream' I → K))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    refine lift_mem (fun T => ?_) y
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    obtain ⟨c, hc⟩ := exists_opWord_eq_algebraMap hw
    refine ⟨c, Eq.symm ?_⟩
    show opWord (w.map (Slice.shift 2)) = _
    rw [opWord_map_shift_two, hc, AlgHom.commutes]
    rfl
  · rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap K _ c, AlgHom.commutes (MonoidAlgebra.lift K _ _ (value K I 2 s 0)) c⟩

end FurtherTheory.SpinPlanar
