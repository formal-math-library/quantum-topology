/-
Tests for the modules over the preprojective algebra of a quiver.
-/
import Canon.Published3.RepresentationTheory.PreprojectiveRep
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tests for the modules over the preprojective algebra of a quiver

* The preprojective algebra by generators and relations: its finite-dimensional modules are the same
  as those defined by linear maps.
* The simple module at a vertex occurs in the top exactly when there is a nonzero homomorphism to
  it, and in the socle exactly when there is one from it.
* Quivers whose doubles are isomorphic, such as two orientations of a graph, have the same modules.
* For a quiver with one vertex and one loop the modules are the pairs of commuting endomorphisms.
* For a triangle with a cyclic orientation the two ways to go to a neighbour and back are equal, and
  need not be zero. Without the signs they would be opposite.
* The projective module at the middle of a path with two edges.
-/

namespace Published3.PreprojectiveRepSanity

open PreprojectiveRep

universe u v v' w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{v'} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The arrows of the double are those of the symmetrified quiver of Mathlib. -/
theorem doubleStar_eq (i : Q) : DoubleStar i = Quiver.Star (U := Quiver.Symmetrify Q) i :=
  rfl

/-- The value of the sum of the arrows into a vertex. -/
theorem incoming_apply (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q)
    (x : (a : DoubleStar i) → M.space a.1) :
    M.incoming i x = ∑ a : DoubleStar i, doubleSign a.2 • M.map a.2.swap (x a) := by
  simp [incoming]

/-- **Out and in.** The arrows out of a vertex followed by those into it are zero. -/
theorem incoming_outgoing (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) (m : M.space i) :
    M.incoming i (fun a => M.map a.2 m) = 0 := by
  refine (incoming_apply M i _).trans (Eq.trans ?_ (LinearMap.congr_fun (M.sum_map_comp_map i) m))
  simp [LinearMap.sum_apply]

/-- A sum over the arrows of the double which leave a vertex. -/
theorem sum_doubleStar {A : Type*} [AddCommMonoid A] (i : Q) (f : DoubleStar i → A) :
    ∑ a, f a = ∑ j, ∑ a : i ⟶ j, f ⟨j, .inl a⟩ + ∑ j, ∑ a : j ⟶ i, f ⟨j, .inr a⟩ := by
  rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_sum_type _

/-- A signed sum over the arrows of the double is a difference of two sums. -/
theorem sum_sign {A : Type*} [AddCommGroup A] (i : Q) (f : DoubleStar i → A) :
    ∑ a, doubleSign a.2 • f a =
      ∑ j, ∑ a : i ⟶ j, f ⟨j, .inl a⟩ - ∑ j, ∑ a : j ⟶ i, f ⟨j, .inr a⟩ := by
  simp [sum_doubleStar, doubleSign, sub_eq_add_neg]

/-- **The relation at a vertex**: the composites `a a*` over the arrows `a` which end there have the
same sum as the composites `a* a` over the arrows `a` which start there. -/
theorem sum_comp_eq_sum_comp (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) :
    ∑ j, ∑ a : j ⟶ i, M.map (.inl a) ∘ₗ M.map (.inr a) =
      ∑ j, ∑ a : i ⟶ j, M.map (.inr a) ∘ₗ M.map (.inl a) :=
  (sub_eq_zero.1 ((sum_sign i _).symm.trans (M.sum_map_comp_map i))).symm

/-! ### The preprojective algebra -/

section Algebra

variable (k Q)

/-- The free algebra on the vertices and the arrows of the double. -/
abbrev Free := FreeAlgebra k (Q ⊕ (i : Q) × DoubleStar i)

variable {Q}

/-- The generator of a vertex. -/
def e (i : Q) : Free k Q := FreeAlgebra.ι k (.inl i)

/-- The generator of an arrow of the double. -/
def x {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : Free k Q := FreeAlgebra.ι k (.inr ⟨i, j, a⟩)

variable (Q)

/-- The relations of the preprojective algebra: those of the path algebra of the double, and the sum
of the commutators `a a* - a* a`. -/
inductive Rel : Free k Q → Free k Q → Prop
  | idempotent (i : Q) : Rel (e k i * e k i) (e k i)
  | orthogonal {i j : Q} (h : i ≠ j) : Rel (e k i * e k j) 0
  | one : Rel (∑ i, e k i) 1
  | target {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : Rel (e k j * x k a) (x k a)
  | source {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : Rel (x k a * e k i) (x k a)
  | commutator : Rel (∑ i : Q, ∑ j, ∑ a : i ⟶ j,
      (x k (.inl a) * x k (Sum.inl a).swap - x k (Sum.inl a).swap * x k (.inl a))) 0

/-- The preprojective algebra of a finite quiver. -/
abbrev Preprojective := RingQuot (Rel k Q)

variable {k Q}

open Classical in
/-- **A module gives a module over the preprojective algebra**: the vertices act by the projections
on the direct sum of the spaces, and the arrows by the linear maps between these spaces. -/
theorem exists_action (M : PreprojectiveRep.{u, v, v', w} k Q) :
    ∃ ρ : Preprojective k Q →ₐ[k] Module.End k ((i : Q) → M.space i),
      (∀ i m, ρ (RingQuot.mkAlgHom k _ (e k i)) m = Pi.single i (m i)) ∧
        ∀ i j (a : (i ⟶ j) ⊕ (j ⟶ i)) m,
          ρ (RingQuot.mkAlgHom k _ (x k a)) m = Pi.single j (M.map a (m i)) := by
  let g : Q ⊕ (i : Q) × DoubleStar i → Module.End k ((i : Q) → M.space i) := Sum.elim
    (fun i => LinearMap.single k M.space i ∘ₗ LinearMap.proj i)
    fun a => LinearMap.single k M.space a.2.1 ∘ₗ M.map a.2.2 ∘ₗ LinearMap.proj a.1
  have he : ∀ i m, FreeAlgebra.lift k g (e k i) m = Pi.single i (m i) := fun i m => by
    simp [e, g]
  have hx : ∀ i j (a : (i ⟶ j) ⊕ (j ⟶ i)) m,
      FreeAlgebra.lift k g (x k a) m = Pi.single j (M.map a (m i)) := fun i j a m => by
    simp [x, g]
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, fun {p q} h => ?_⟩, fun i m => ?_,
    fun i j a m => ?_⟩
  · refine LinearMap.ext fun m => ?_
    cases h with
    | idempotent i => simp [he]
    | orthogonal h => simp [he, h]
    | one => simp [LinearMap.sum_apply, he, Finset.univ_sum_single]
    | target a => simp [he, hx]
    | source a => simp [he, hx]
    | commutator =>
      have h (i : Q) : ∑ j, ∑ a : j ⟶ i, M.map (.inl a) (M.map (.inr a) (m i)) =
          ∑ j, ∑ a : i ⟶ j, M.map (.inr a) (M.map (.inl a) (m i)) := by
        simpa [LinearMap.sum_apply] using LinearMap.congr_fun (sum_comp_eq_sum_comp M i) (m i)
      simp only [map_sum, map_sub, map_mul, map_zero, LinearMap.sum_apply, LinearMap.sub_apply,
        Module.End.mul_apply, hx, Pi.single_eq_same, Finset.sum_sub_distrib, Sum.swap_inl,
        LinearMap.zero_apply, sub_eq_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [map_sum, LinearMap.coe_single] using congrArg (LinearMap.single k M.space i) (h i)
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, he]
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, hx]

/-- **Every finite-dimensional module over the preprojective algebra arises in this way**: it is the
direct sum of the spaces at the vertices, and the vertices and the arrows act as above. -/
theorem exists_rep {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Preprojective k Q →ₐ[k] Module.End k W) :
    ∃ (M : PreprojectiveRep.{u, v, v', w} k Q) (φ : ∀ i, M.space i →ₗ[k] W),
      (∀ m, ∃! n : (i : Q) → M.space i, ∑ i, φ i (n i) = m) ∧
      (∀ i m, ρ (RingQuot.mkAlgHom k _ (e k i)) (φ i m) = φ i m) ∧
        ∀ i j (a : (i ⟶ j) ⊕ (j ⟶ i)) m,
          ρ (RingQuot.mkAlgHom k _ (x k a)) (φ i m) = φ j (M.map a m) := by
  let E (i : Q) : Module.End k W := ρ (RingQuot.mkAlgHom k _ (e k i))
  let X {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) : Module.End k W := ρ (RingQuot.mkAlgHom k _ (x k a))
  have hrel {p q : Free k Q} (h : Rel k Q p q) :
      ρ (RingQuot.mkAlgHom k _ p) = ρ (RingQuot.mkAlgHom k _ q) :=
    congrArg ρ (RingQuot.mkAlgHom_rel k h)
  have hE (i : Q) (m : W) : E i (E i m) = E i m := by
    simpa using LinearMap.congr_fun (hrel (.idempotent i)) m
  have hE' {i j : Q} (h : i ≠ j) (m : W) : E i (E j m) = 0 := by
    simpa using LinearMap.congr_fun (hrel (.orthogonal h)) m
  have h1 (m : W) : ∑ i, E i m = m := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun (hrel .one) m
  have ht {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) (m : W) : E j (X a m) = X a m := by
    simpa using LinearMap.congr_fun (hrel (.target a)) m
  have hs {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) (m : W) : X a (E i m) = X a m := by
    simpa using LinearMap.congr_fun (hrel (.source a)) m
  have hc (m : W) : ∑ i : Q, ∑ j, ∑ a : i ⟶ j,
      (X (.inl a) (X (Sum.inl a).swap m) - X (Sum.inl a).swap (X (.inl a) m)) = 0 := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun (hrel .commutator) m
  have h0 {i j l : Q} (a : (j ⟶ l) ⊕ (l ⟶ j)) (h : j ≠ i) (m : W) : X a (E i m) = 0 := by
    rw [← hs, hE' h, map_zero]
  have hi (i : Q) (m : W) :
      ∑ a : DoubleStar i, doubleSign a.2 • X a.2.swap (X a.2 (E i m)) = 0 := by
    have hA : ∑ p, ∑ q, ∑ a : p ⟶ q, X (.inl a) (X (Sum.inl a).swap (E i m)) =
        ∑ p, ∑ a : p ⟶ i, X (.inl a) (X (Sum.inl a).swap (E i m)) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_eq_single i
        (fun q _ h => Finset.sum_eq_zero fun a _ => by rw [h0 _ h, map_zero]) (by simp)
    have hB : ∑ p, ∑ q, ∑ a : p ⟶ q, X (Sum.inl a).swap (X (.inl a) (E i m)) =
        ∑ q, ∑ a : i ⟶ q, X (Sum.inl a).swap (X (.inl a) (E i m)) :=
      Finset.sum_eq_single i (fun p _ h => Finset.sum_eq_zero fun q _ =>
        Finset.sum_eq_zero fun a _ => by rw [h0 _ h, map_zero]) (by simp)
    have h := hc (E i m)
    simp only [Finset.sum_sub_distrib] at h
    rw [hA, hB, sub_eq_zero] at h
    exact (sum_sign i _).trans (sub_eq_zero.2 h.symm)
  refine ⟨{ space := fun i => LinearMap.range (E i)
            map := fun {i j} a => (X a).restrict fun m _ => ⟨X a m, ht a m⟩
            sum_map_comp_map := fun i => LinearMap.ext fun m => Subtype.ext ?_ },
    fun i => (LinearMap.range (E i)).subtype, fun m => ?_, ?_, fun _ _ _ _ => rfl⟩
  · obtain ⟨_, m, rfl⟩ := m
    refine Eq.trans ?_ (hi i m)
    simp [LinearMap.sum_apply]
    rfl
  · refine ⟨fun i => ⟨E i m, m, rfl⟩, h1 m, fun n hn => funext fun i => Subtype.ext ?_⟩
    have hn' (j : Q) : E j (n j) = n j := by
      obtain ⟨_, m, rfl⟩ := n j
      exact hE j m
    refine (hn' i).symm.trans (Eq.trans ?_ (congrArg (E i) hn))
    rw [map_sum, Finset.sum_eq_single i]
    · rfl
    · exact fun j _ h => (congrArg (E i) (hn' j)).symm.trans (hE' h.symm _)
    · simp
  · rintro i ⟨_, m, rfl⟩
    exact hE i m

end Algebra

/-! ### The simple modules -/

/-- The simple module at the vertex `i`: the field at `i`, zero at the other vertices. -/
def simple [DecidableEq Q] (k : Type u) [Field k] (i : Q) : PreprojectiveRep.{u, v, v', u} k Q where
  space j := ↥(if j = i then (⊤ : Submodule k k) else ⊥)
  map _ := 0
  sum_map_comp_map _ := Finset.sum_eq_zero fun _ _ => by rw [LinearMap.zero_comp, smul_zero]

/-- The simple module at `i` occurs in the top of `M` exactly when `M` has a nonzero homomorphism to
it. -/
theorem isInTop_iff [DecidableEq Q] (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) :
    M.IsInTop i ↔ ∃ f : Hom M (simple k i), f.app i ≠ 0 := by
  have hrange : ∀ {j} (a : (j ⟶ i) ⊕ (i ⟶ j)),
      LinearMap.range (M.map a) ≤ LinearMap.range (M.incoming i) := by
    classical
    rintro j a _ ⟨y, rfl⟩
    refine ⟨Pi.single (⟨j, a.swap⟩ : DoubleStar i) (doubleSign a.swap • y), ?_⟩
    rw [incoming_apply, Finset.sum_eq_single (⟨j, a.swap⟩ : DoubleStar i)]
    · cases a <;> simp [doubleSign]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · exact fun h => absurd (Finset.mem_univ _) h
  constructor
  · intro h
    have hlt : LinearMap.range (M.incoming i) < ⊤ :=
      lt_top_iff_ne_top.2 fun h1 => h (LinearMap.range_eq_top.1 h1)
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let g : (j : Q) → M.space j →ₗ[k] k := Function.update (fun _ => 0) i f
    have hg : ∀ j, j ≠ i → g j = 0 := fun j hj => Function.update_of_ne hj _ _
    have hgi : g i = f := Function.update_self _ _ _
    refine ⟨⟨fun j => LinearMap.codRestrict _ (g j) fun y => ?_, fun {j l} a => ?_⟩,
      fun h0 => hf ?_⟩
    · by_cases hj : j = i
      · rw [if_pos hj]
        trivial
      · rw [if_neg hj, hg j hj]
        rfl
    · refine LinearMap.ext fun y => Subtype.ext ?_
      change g l (M.map a y) = 0
      by_cases hl : l = i
      · subst hl
        rw [hgi]
        exact hle (hrange a ⟨y, rfl⟩)
      · rw [hg l hl]
        rfl
    · rw [← hgi]
      exact LinearMap.ext fun y => congrArg Subtype.val (DFunLike.congr_fun h0 y)
  · rintro ⟨f, hf⟩ hs
    refine hf (LinearMap.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := hs y
    have h1 : ∀ a : DoubleStar i, f.app i (M.map a.2.swap (y a)) = 0 := fun a =>
      DFunLike.congr_fun (f.app_comp_map a.2.swap) (y a)
    rw [incoming_apply, map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [map_zsmul, h1, smul_zero]

/-- The simple module at `i` occurs in the socle of `M` exactly when it has a nonzero homomorphism
to `M`. -/
theorem isSocleFree_iff [DecidableEq Q] (M : PreprojectiveRep.{u, v, v', w} k Q) (i : Q) :
    M.IsSocleFree i ↔ ∀ f : Hom (simple k i) M, f.app i = 0 := by
  have h1 : (1 : k) ∈ (if i = i then (⊤ : Submodule k k) else ⊥) := by
    rw [if_pos rfl]
    trivial
  constructor
  · refine fun hM f => LinearMap.ext fun t => hM _ fun j a => ?_
    have h2 : f.app j ((simple k i).map a t) = M.map a (f.app i t) :=
      DFunLike.congr_fun (f.app_comp_map a) t
    exact h2.symm.trans (map_zero (f.app j))
  · intro hM y hy
    let g : (j : Q) → k →ₗ[k] M.space j :=
      Function.update (fun _ => 0) i (LinearMap.toSpanSingleton k _ y)
    have hg : ∀ j, j ≠ i → g j = 0 := fun j hj => Function.update_of_ne hj _ _
    have hgi : g i = LinearMap.toSpanSingleton k _ y := Function.update_self _ _ _
    have h2 := hM ⟨fun j => g j ∘ₗ Submodule.subtype _, fun {j l} a => LinearMap.ext fun t => ?_⟩
    · have h3 := DFunLike.congr_fun h2 ⟨1, h1⟩
      change g i 1 = 0 at h3
      rwa [hgi, LinearMap.toSpanSingleton_apply, one_smul] at h3
    · refine (map_zero (g l)).trans ?_
      change 0 = M.map a (g j (t : ↥(if j = i then (⊤ : Submodule k k) else ⊥)).1)
      by_cases hj : j = i
      · subst hj
        rw [hgi, LinearMap.toSpanSingleton_apply, map_smul, hy _ a, smul_zero]
      · rw [hg j hj, LinearMap.zero_apply, map_zero]

/-! ### The orientation -/

/-- **The orientation does not matter.** If the double of `Q'` is isomorphic to the double of `Q`,
with the same pairs of opposite arrows, then every module for `Q` gives one for `Q'`. The maps of
some arrows change their signs. -/
theorem exists_reorientation {Q' : Type v} [Quiver.{v'} Q'] [Fintype Q']
    [∀ i j : Q', Fintype (i ⟶ j)] (f : Q' ≃ Q)
    (e : ∀ i j : Q', (i ⟶ j) ⊕ (j ⟶ i) ≃ (f i ⟶ f j) ⊕ (f j ⟶ f i))
    (he : ∀ i j a, e j i a.swap = (e i j a).swap) (M : PreprojectiveRep.{u, v, v', w} k Q) :
    ∃ (N : PreprojectiveRep.{u, v, v', w} k Q') (φ : ∀ i, N.space i ≃ₗ[k] M.space (f i)),
      ∀ i j (a : (i ⟶ j) ⊕ (j ⟶ i)), ∃ c : ℤˣ, ∀ m,
        φ j (N.map a m) = c • M.map (e i j a) (φ i m) := by
  let c {i j : Q'} (a : (i ⟶ j) ⊕ (j ⟶ i)) : ℤˣ :=
    a.elim (fun _ => 1) fun _ => (e i j a).elim (fun _ => -1) fun _ => 1
  have hc {i j : Q'} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
      doubleSign a * (c a.swap * c a : ℤˣ) = doubleSign (e i j a) := by
    cases a with
    | inl a =>
      have h : e j i (.inr a) = (e i j (.inl a)).swap := he i j (.inl a)
      change 1 * (((e j i (.inr a)).elim (fun _ => -1) (fun _ => 1) * 1 : ℤˣ) : ℤ) = _
      rw [h]
      cases e i j (.inl a) <;> rfl
    | inr a =>
      change -1 * ((1 * (e i j (.inr a)).elim (fun _ => -1) (fun _ => 1) : ℤˣ) : ℤ) = _
      cases e i j (.inr a) <;> rfl
  refine ⟨{ space := fun i => M.space (f i)
            map := fun {i j} a => c a • M.map (e i j a)
            sum_map_comp_map := fun i => ?_ }, fun i => LinearEquiv.refl k _,
    fun i j a => ⟨c a, fun _ => rfl⟩⟩
  refine Eq.trans ?_ (M.sum_map_comp_map (f i))
  refine Fintype.sum_equiv (f.sigmaCongr (e i)) _ _ fun a => LinearMap.ext fun m => ?_
  change doubleSign a.2 • c a.2.swap • M.map (e _ _ a.2.swap) (c a.2 • M.map (e _ _ a.2) m) =
    doubleSign (e _ _ a.2) • M.map (e _ _ a.2).swap (M.map (e _ _ a.2) m)
  rw [← hc, he, Units.smul_def, Units.smul_def, map_zsmul, smul_smul, smul_smul, Units.val_mul,
    mul_assoc]

/-! ### Examples -/

/-- The quiver with the vertices `V` which has one arrow from `i` to `j` if `r i j` holds. -/
structure RelQuiver {V : Type} (r : V → V → Prop) where
  /-- The vertex. -/
  vertex : V
deriving DecidableEq

namespace RelQuiver

variable {V : Type} {r : V → V → Prop}

instance [Fintype V] : Fintype (RelQuiver r) :=
  Fintype.ofEquiv V ⟨mk, vertex, fun _ => rfl, fun _ => rfl⟩

instance : Quiver (RelQuiver r) := ⟨fun i j => PLift (r i.vertex j.vertex)⟩

instance [DecidableRel r] (i j : RelQuiver r) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (PLift (r i.vertex j.vertex)))

variable [Fintype V] [DecidableRel r] {A : Type*} [AddCommMonoid A]

/-- A sum over the arrows out of a vertex with one such arrow. -/
theorem sum_out {i : V} (j : V) (h : r i j) (h' : ∀ l, r i l → l = j)
    (f : (l : RelQuiver r) → ((⟨i⟩ : RelQuiver r) ⟶ l) → A) :
    ∑ l, ∑ a, f l a = f ⟨j⟩ ⟨h⟩ := by
  rw [Fintype.sum_eq_single ⟨j⟩ fun l hl => Finset.sum_eq_zero fun a _ =>
    (hl (congrArg mk (h' _ a.down))).elim]
  exact Fintype.sum_eq_single (⟨h⟩ : PLift (r i j)) fun a ha => (ha rfl).elim

/-- A sum over the arrows into a vertex with one such arrow. -/
theorem sum_in {i : V} (j : V) (h : r j i) (h' : ∀ l, r l i → l = j)
    (f : (l : RelQuiver r) → (l ⟶ (⟨i⟩ : RelQuiver r)) → A) :
    ∑ l, ∑ a, f l a = f ⟨j⟩ ⟨h⟩ := by
  rw [Fintype.sum_eq_single ⟨j⟩ fun l hl => Finset.sum_eq_zero fun a _ =>
    (hl (congrArg mk (h' _ a.down))).elim]
  exact Fintype.sum_eq_single (⟨h⟩ : PLift (r j i)) fun a ha => (ha rfl).elim

end RelQuiver

/-- The quiver with one vertex and one loop. -/
abbrev Loop := RelQuiver fun _ _ : Unit => True

/-- **The modules for one loop** are the pairs of commuting endomorphisms. -/
theorem loop_iff {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (A B : W →ₗ[k] W) : (∃ (M : PreprojectiveRep.{u, 0, 0, w} k Loop)
      (φ : M.space ⟨()⟩ ≃ₗ[k] W), (∀ m, φ (M.map (.inl ⟨trivial⟩) m) = A (φ m)) ∧
        ∀ m, φ (M.map (.inr ⟨trivial⟩) m) = B (φ m)) ↔ A ∘ₗ B = B ∘ₗ A := by
  constructor
  · rintro ⟨M, φ, hA, hB⟩
    have h := sum_comp_eq_sum_comp M ⟨()⟩
    rw [RelQuiver.sum_in () trivial fun _ _ => rfl,
      RelQuiver.sum_out () trivial fun _ _ => rfl] at h
    refine LinearMap.ext fun m => ?_
    obtain ⟨m, rfl⟩ := φ.surjective m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hA, ← hB, ← hA, ← hB]
    exact congrArg φ (LinearMap.congr_fun h m)
  · intro h
    refine ⟨⟨fun _ => W, fun a => a.elim (fun _ => A) fun _ => B, fun i => ?_⟩,
      LinearEquiv.refl k W, fun _ => rfl, fun _ => rfl⟩
    rw [sum_sign, RelQuiver.sum_in () trivial fun _ _ => rfl,
      RelQuiver.sum_out () trivial fun _ _ => rfl]
    exact sub_eq_zero.2 h.symm

/-- The triangle with a cyclic orientation. -/
abbrev Triangle := RelQuiver fun i j : Fin 3 => j = i + 1

/-- **The two ways from a vertex of a triangle to a neighbour and back are equal.** Without the
signs in the relation they would be opposite. -/
theorem triangle_comp_eq (M : PreprojectiveRep.{u, 0, 0, w} k Triangle) (i : Fin 3) :
    M.map (i := ⟨i + 1⟩) (j := ⟨i⟩) (.inr ⟨rfl⟩) ∘ₗ M.map (.inl ⟨rfl⟩) =
      M.map (i := ⟨i - 1⟩) (j := ⟨i⟩) (.inl ⟨(sub_add_cancel i 1).symm⟩) ∘ₗ
        M.map (.inr ⟨(sub_add_cancel i 1).symm⟩) := by
  have h := sum_comp_eq_sum_comp M ⟨i⟩
  rw [RelQuiver.sum_in (i - 1) (sub_add_cancel i 1).symm fun _ h => eq_sub_of_add_eq h.symm,
    RelQuiver.sum_out (r := fun i j => j = i + 1) (i + 1) rfl fun _ h => h] at h
  exact h.symm

/-- These ways need not be zero: the field at each vertex, with the identity along every arrow in
both directions, is a module. -/
theorem exists_triangle (k : Type u) [Field k] : ∃ M : PreprojectiveRep.{u, 0, 0, u} k Triangle,
    ∀ i : Fin 3, Nontrivial (M.space ⟨i⟩) ∧
      M.map (i := ⟨i + 1⟩) (j := ⟨i⟩) (.inr ⟨rfl⟩) ∘ₗ M.map (.inl ⟨rfl⟩) = LinearMap.id := by
  refine ⟨⟨fun _ => k, fun _ => LinearMap.id, fun ⟨i⟩ => ?_⟩,
    fun _ => ⟨(inferInstance : Nontrivial k), rfl⟩⟩
  rw [sum_sign,
    RelQuiver.sum_in (i - 1) (sub_add_cancel i 1).symm fun _ h => eq_sub_of_add_eq h.symm,
    RelQuiver.sum_out (r := fun i j => j = i + 1) (i + 1) rfl fun _ h => h]
  exact sub_self _

/-- The quiver with one arrow, from the vertex `0` to the vertex `1`. -/
abbrev Edge := RelQuiver fun i j : Fin 2 => i = 0 ∧ j = 1

/-- The module for one arrow that has the field at both vertices, the identity along the arrow and
zero in the other direction. -/
def edge (k : Type u) [Field k] : PreprojectiveRep.{u, 0, 0, u} k Edge where
  space _ := k
  map a := a.elim (fun _ => LinearMap.id) fun _ => 0
  sum_map_comp_map _ := Finset.sum_eq_zero fun ⟨_, a⟩ _ => by
    cases a
    · exact smul_zero _
    · exact smul_zero _

/-- The simple modules at `0` and at `1` are the top and the socle of this module. -/
theorem edge_top_socle : ((edge k).IsInTop ⟨0⟩ ∧ ¬ (edge k).IsInTop ⟨1⟩) ∧
    (edge k).IsSocleFree ⟨0⟩ ∧ ¬ (edge k).IsSocleFree ⟨1⟩ := by
  refine ⟨⟨fun h => ?_, fun h => h fun y => ⟨fun _ => -y, ?_⟩⟩,
    fun x hx => hx ⟨1⟩ (.inl ⟨rfl, rfl⟩), fun h => ?_⟩
  · obtain ⟨x, hx⟩ := h (1 : k)
    refine one_ne_zero (α := k) (hx.symm.trans ((incoming_apply _ _ _).trans ?_))
    refine Finset.sum_eq_zero fun ⟨_, a⟩ _ => ?_
    rcases a with a | a
    · exact smul_zero (1 : ℤ)
    · exact absurd a.down.2 (by decide)
  · refine (incoming_apply _ _ _).trans ((sum_sign _ _).trans ?_)
    rw [RelQuiver.sum_in 0 ⟨rfl, rfl⟩ fun _ h => h.1, Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun a _ => absurd a.down.1 (by decide)]
    exact (zero_sub _).trans (neg_neg y)
  · refine one_ne_zero (α := k) (h (1 : k) fun _ a => ?_)
    rcases a with a | a
    · exact absurd a.down.1 (by decide)
    · rfl

/-- The path with two arrows, from the vertex `none` to `some true` and to `some false`. -/
abbrev Path := RelQuiver fun i j : Option Bool => i = none ∧ j ≠ none

/-- The two arrows of the path. -/
def arrow (b : Bool) : (⟨none⟩ : Path) ⟶ ⟨some b⟩ := ⟨rfl, nofun⟩

/-- The sum over the arrows out of the middle of the path has two terms. -/
theorem sum_path {A : Type*} [AddCommMonoid A] (f : (l : Path) → ((⟨none⟩ : Path) ⟶ l) → A) :
    ∑ l, ∑ a, f l a = f _ (arrow true) + f _ (arrow false) := by
  rw [Fintype.sum_eq_add ⟨some true⟩ ⟨some false⟩ (by decide)]
  · exact congrArg₂ _ (Fintype.sum_eq_single (arrow true) fun a ha => (ha rfl).elim)
      (Fintype.sum_eq_single (arrow false) fun a ha => (ha rfl).elim)
  · rintro ⟨_ | _ | _⟩ ⟨h1, h2⟩
    · exact Finset.sum_eq_zero fun a _ => (a.down.2 rfl).elim
    · exact (h2 rfl).elim
    · exact (h1 rfl).elim

/-- The projective module at the middle of the path. It has dimension two there and dimension one at
both ends. -/
def middle (k : Type u) [Field k] : PreprojectiveRep.{u, 0, 0, u} k Path where
  space i := i.vertex.elim (k × k) fun _ => k
  addCommGroup
    | ⟨none⟩ => inferInstanceAs (AddCommGroup (k × k))
    | ⟨some _⟩ => inferInstanceAs (AddCommGroup k)
  module
    | ⟨none⟩ => inferInstanceAs (Module k (k × k))
    | ⟨some _⟩ => inferInstanceAs (Module k k)
  finiteDimensional
    | ⟨none⟩ => inferInstanceAs (FiniteDimensional k (k × k))
    | ⟨some _⟩ => inferInstanceAs (FiniteDimensional k k)
  map {i j} _ := match i, j with
    | ⟨none⟩, ⟨none⟩ => 0
    | ⟨none⟩, ⟨some _⟩ => LinearMap.fst k k k
    | ⟨some b⟩, ⟨none⟩ => bif b then LinearMap.inr k k k else -LinearMap.inr k k k
    | ⟨some _⟩, ⟨some _⟩ => 0
  sum_map_comp_map
    | ⟨none⟩ => by
      rw [sum_sign, sum_path, Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ =>
        (a.down.2 rfl).elim, sub_zero]
      exact add_neg_cancel (LinearMap.inr k k k ∘ₗ LinearMap.fst k k k)
    | ⟨some b⟩ => by
      have h : LinearMap.fst k k k ∘ₗ
          (bif b then LinearMap.inr k k k else -LinearMap.inr k k k) = 0 := by
        cases b
        · exact LinearMap.ext fun _ => neg_zero
        · rfl
      refine Finset.sum_eq_zero ?_
      rintro ⟨⟨_ | _⟩, a | a⟩ _
      · exact absurd a.down.1 nofun
      · exact (congrArg _ h).trans (smul_zero (-1 : ℤ))
      · exact absurd a.down.1 nofun
      · exact absurd a.down.1 nofun

/-- The composites there and back along an arrow need not be zero one by one. -/
theorem exists_comp_ne_zero (k : Type u) [Field k] : ∃ M : PreprojectiveRep.{u, 0, 0, u} k Path,
    M.map (.inr (arrow true)) ∘ₗ M.map (.inl (arrow true)) ≠ 0 :=
  ⟨middle k, fun h => one_ne_zero (α := k) (congrArg Prod.snd (LinearMap.congr_fun h (1, 0)))⟩

/-- The homomorphisms from this module to a module `M` are given by the vectors of `M` at the middle
of the path. -/
theorem middle_projective (M : PreprojectiveRep.{u, 0, 0, w} k Path) (m : M.space ⟨none⟩) :
    ∃! f : Hom (middle k) M, f.app ⟨none⟩ (1, 0) = m := by
  let c : M.space ⟨none⟩ := M.map (.inr (arrow true)) (M.map (.inl (arrow true)) m)
  have hc (b : Bool) :
      M.map (.inr (arrow b)) (M.map (.inl (arrow b)) m) = bif b then c else -c := by
    have h := LinearMap.congr_fun (sum_comp_eq_sum_comp M ⟨none⟩) m
    rw [sum_path, Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ =>
      (a.down.2 rfl).elim] at h
    cases b
    · exact eq_neg_of_add_eq_zero_right h.symm
    · rfl
  have hM (b : Bool) (y : M.space ⟨some b⟩) :
      M.map (.inl (arrow b)) (M.map (.inr (arrow b)) y) = 0 := by
    have h := LinearMap.congr_fun (sum_comp_eq_sum_comp M ⟨some b⟩) y
    rw [RelQuiver.sum_in none ⟨rfl, nofun⟩ fun _ h => h.1, Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun a _ => absurd a.down.1 nofun] at h
    exact h
  have h0 (b : Bool) : M.map (.inl (arrow b)) c = 0 := by
    have h := hM b (M.map (.inl (arrow b)) m)
    rw [hc] at h
    cases b
    · exact neg_eq_zero.1 ((map_neg _ _).symm.trans h)
    · exact h
  let f : (i : Path) → (middle k).space i →ₗ[k] M.space i
    | ⟨none⟩ => LinearMap.coprod (LinearMap.toSpanSingleton k _ m) (LinearMap.toSpanSingleton k _ c)
    | ⟨some b⟩ => LinearMap.toSpanSingleton k _ (M.map (.inl (arrow b)) m)
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ (h | h)
    · exact (h.down.2 rfl).elim
    · exact (h.down.2 rfl).elim
    · refine LinearMap.ext fun y : k × k => ?_
      change y.1 • M.map _ m = M.map _ (y.1 • m + y.2 • c)
      rw [map_add, map_smul, map_smul]
      exact (add_zero _).symm.trans (congrArg _ ((congrArg _ (h0 b)).trans (smul_zero _)).symm)
    · exact absurd h.down.1 nofun
    · exact absurd h.down.1 nofun
    · refine LinearMap.ext fun y : k => ?_
      change f ⟨none⟩ ((bif a then LinearMap.inr k k k else -LinearMap.inr k k k) y) =
        M.map (.inr (arrow a)) (y • M.map (.inl (arrow a)) m)
      rw [map_smul, hc]
      cases a
      · change (-0 : k) • m + (-y) • c = y • -c
        rw [neg_zero, zero_smul, zero_add, neg_smul, smul_neg]
      · change (0 : k) • m + y • c = y • c
        rw [zero_smul, zero_add]
    · exact absurd h.down.1 nofun
    · exact absurd h.down.1 nofun
  · change (1 : k) • m + (0 : k) • c = m
    rw [one_smul, zero_smul, add_zero]
  · intro g hg
    have h1 (y : k) : g.app ⟨none⟩ (y, 0) = y • m := by
      rw [← hg]
      refine Eq.trans (congrArg (g.app ⟨none⟩) (?_ : _ = y • ((1, 0) : k × k))) (map_smul _ y _)
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    have h2 (b : Bool) (y : k) : g.app ⟨some b⟩ y = y • M.map (.inl (arrow b)) m := by
      refine (LinearMap.congr_fun (g.app_comp_map (.inl (arrow b))) (y, 0)).trans ?_
      exact (congrArg (M.map (.inl (arrow b))) (h1 y)).trans (map_smul _ y m)
    refine Hom.ext (funext fun i => ?_)
    rcases i with ⟨_ | b⟩
    · refine LinearMap.ext fun y : k × k => ?_
      have h3 : g.app ⟨none⟩ (0, y.2) = y.2 • c := by
        refine (LinearMap.congr_fun (g.app_comp_map (.inr (arrow true))) y.2).trans ?_
        exact (congrArg (M.map (.inr (arrow true))) (h2 true y.2)).trans (map_smul _ _ _)
      refine Eq.trans ?_ ((map_add (g.app ⟨none⟩) (y.1, 0) (0, y.2)).trans
        (congrArg₂ _ (h1 _) h3))
      exact congrArg (g.app ⟨none⟩) (Prod.ext (add_zero _).symm (zero_add _).symm)
    · exact LinearMap.ext fun y => h2 b y

end Published3.PreprojectiveRepSanity
