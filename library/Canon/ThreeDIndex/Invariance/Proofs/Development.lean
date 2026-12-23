/-
Developments of glued tetrahedra and the holonomy of their peripheral cycles.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.ThreeDIndex.SideFlux
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Developments and peripheral holonomy

A development of glued tetrahedra gives each tetrahedron four vertices in a set on which a group
acts and each side a group element carrying the vertices of the neighbour onto the shared ones; the
lifted tetrahedra are then the pairs of a group element and a tetrahedron.  A shift assigns to a
group element and a point an element of an abelian group, additively along compositions, like the
translation parts of parabolic maps.  The holonomy of a cycle on the cusp triangulations is the sum
of the shifts across the crossed sides, weighted by the fluxes.

## Main definitions

* `SpineCalculus.Development`, `SpineCalculus.Development.gauge`
* `SpineCalculus.Shift`, `SpineCalculus.Development.holonomy`

## Main results

* `SpineCalculus.Development.sum_flux_mul_potential`: differences of potentials integrate to zero.
* `SpineCalculus.Development.holonomy_gauge`: the holonomy does not depend on the base lifts.
* `SpineCalculus.Development.holonomy_eq_zero_of_mem_boundaries`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A development of glued tetrahedra: vertices in a set with a group action, and for each side
the element that carries the neighbour's vertices onto those of the side. -/
structure Development (G P : Type*) [Group G] [MulAction G P] where
  /-- The vertices of the base lift of each tetrahedron. -/
  vertex : T.Tet → Fin 4 → P
  /-- The element that moves the base lift of the neighbour next to that of the tetrahedron. -/
  deck : T.Tet → Fin 4 → G
  deck_neighbour : ∀ t b,
    deck (T.neighbourSide t b).1 (T.neighbourSide t b).2 = (deck t b)⁻¹
  vertex_neighbour : ∀ t b a, a ≠ b →
    deck t b • vertex (T.neighbourSide t b).1 (T.gluingPerm t b a) = vertex t a

/-- A shift: an additive cocycle of a group action with values in an abelian group. -/
structure Shift (G P A : Type*) [Group G] [MulAction G P] [AddCommGroup A] where
  /-- The shift of an element at a point. -/
  shift : G → P → A
  shift_mul : ∀ g h p, shift (g * h) p = shift g (h • p) + shift h p

variable {T} {G P A : Type*} [Group G] [MulAction G P] [AddCommGroup A]

/-- The identity has shift zero. -/
theorem Shift.shift_one (ξ : Shift G P A) (p : P) : ξ.shift 1 p = 0 := by
  simpa using ξ.shift_mul 1 1 p

/-- The shift of an inverse is the negative shift. -/
theorem Shift.shift_inv (ξ : Shift G P A) (g : G) (p : P) :
    ξ.shift g⁻¹ (g • p) = -ξ.shift g p := by
  have h := ξ.shift_mul g⁻¹ g p
  rw [inv_mul_cancel, ξ.shift_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

namespace Development

variable (D : Development T G P) (ξ : Shift G P A)

/-- The shift across the side opposite to `b` at the vertex `a`. -/
def crossing (t : T.Tet) (a b : Fin 4) : A :=
  ξ.shift (D.deck t b) (D.vertex (T.neighbourSide t b).1 (T.gluingPerm t b a))

/-- The crossing back has the negative shift. -/
theorem crossing_neighbour (t : T.Tet) (a b : Fin 4) (h : a ≠ b) :
    D.crossing ξ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
      -D.crossing ξ t a b := by
  simp only [crossing, T.gluingPerm_neighbourSide, Equiv.symm_apply_apply,
    T.neighbourSide_neighbourSide, D.deck_neighbour]
  rw [← D.vertex_neighbour t b a h, ξ.shift_inv]

/-- The change of base lifts by `k`: the lift of `t` is moved by `k t`. -/
def gauge (k : T.Tet → G) : Development T G P where
  vertex t a := k t • D.vertex t a
  deck t b := k t * D.deck t b * (k (T.neighbourSide t b).1)⁻¹
  deck_neighbour t b := by
    rw [D.deck_neighbour, T.neighbourSide_neighbourSide]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  vertex_neighbour t b a h := by
    rw [smul_smul, inv_mul_cancel_right, mul_smul, D.vertex_neighbour t b a h]

/-- The holonomy of a cycle on the cusp triangulations: the shifts across the sides weighted by
the fluxes, each face once. -/
def holonomy : T.peripheralCycles →+ A where
  toFun φ := ∑ f, ∑ a with a ≠ (T.side (f, false)).2,
    φ.1 (T.side (f, false)).1 a (T.side (f, false)).2 •
      D.crossing ξ (T.side (f, false)).1 a (T.side (f, false)).2
  map_zero' := by simp
  map_add' φ ψ := by simp [add_smul, sum_add_distrib]

/-- The holonomy as a sum over the faces. -/
theorem holonomy_apply (φ : T.peripheralCycles) :
    D.holonomy ξ φ = ∑ f, ∑ a with a ≠ (T.side (f, false)).2,
      φ.1 (T.side (f, false)).1 a (T.side (f, false)).2 •
        D.crossing ξ (T.side (f, false)).1 a (T.side (f, false)).2 :=
  rfl

/-- A sum over all sides is a sum over the two sides of each face. -/
theorem sum_sides {R : Type*} [AddCommMonoid R] (F : T.Tet → Fin 4 → R) :
    ∑ t, ∑ b, F t b = ∑ f, (F (T.side (f, false)).1 (T.side (f, false)).2 +
      F (T.side (f, true)).1 (T.side (f, true)).2) := by
  rw [← Fintype.sum_prod_type' (f := F), ← Equiv.sum_comp T.side, Fintype.sum_prod_type]
  exact sum_congr rfl fun f _ => by rw [Fintype.sum_bool, add_comm]

/-- The vertices of the second side of a face are the images of those of the first. -/
theorem sum_perm {R : Type*} [AddCommMonoid R] (f : T.Face) (F : Fin 4 → R) :
    ∑ a with a ≠ (T.side (f, true)).2, F a =
      ∑ a with a ≠ (T.side (f, false)).2, F (T.perm f a) := by
  refine (Finset.sum_equiv (T.perm f) (fun a => ?_) fun a _ => rfl).symm
  simp only [mem_filter, mem_univ, true_and, ne_eq, ← T.perm_apex f, EmbeddingLike.apply_eq_iff_eq]

/-- The differences of a potential on the truncation triangles, weighted by the fluxes of a cycle,
sum to zero. -/
theorem sum_flux_mul_potential {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (π : T.Tet → Fin 4 → A) :
    ∑ f, ∑ a with a ≠ (T.side (f, false)).2,
      φ (T.side (f, false)).1 a (T.side (f, false)).2 •
        (π (T.side (f, true)).1 (T.perm f a) - π (T.side (f, false)).1 a) = 0 := by
  have hz : ∑ t, ∑ b, ∑ a with a ≠ b, φ t a b • π t a = 0 := by
    refine sum_eq_zero fun t _ => ?_
    have e : ∀ b, (∑ a with a ≠ b, φ t a b • π t a) = ∑ a, φ t a b • π t a := fun b =>
      sum_subset (filter_subset _ _) fun a _ ha => by
        obtain rfl : a = b := by simpa using ha
        rw [peripheralCycle_self hφ, zero_smul]
    rw [sum_congr rfl fun b _ => e b, sum_comm]
    exact sum_eq_zero fun a _ => by rw [← sum_smul, peripheralCycle_sum hφ, zero_smul]
  rw [sum_sides] at hz
  rw [← neg_eq_zero, ← hz, ← sum_neg_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_perm f, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [peripheralCycle_glue hφ f (mem_filter.1 ha).2, neg_smul, smul_sub]
  abel

/-- The holonomy does not depend on the base lifts. -/
theorem holonomy_gauge (k : T.Tet → G) (φ : T.peripheralCycles) :
    (D.gauge k).holonomy ξ φ = D.holonomy ξ φ := by
  rw [← sub_eq_zero, holonomy_apply, holonomy_apply, ← sum_sub_distrib,
    ← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans ?_ (sum_flux_mul_potential φ.2 fun t a => ξ.shift (k t) (D.vertex t a))
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  set t := (T.side (f, false)).1
  set b := (T.side (f, false)).2
  rw [← smul_sub, ← smul_neg]
  congr 1
  simp only [crossing, gauge]
  rw [← T.gluingPerm_side_false f, ← T.neighbourSide_side_false f]
  set t' := (T.neighbourSide t b).1
  set a' := T.gluingPerm t b a
  have hv : D.deck t b • D.vertex t' a' = D.vertex t a :=
    D.vertex_neighbour t b a (mem_filter.1 ha).2
  rw [ξ.shift_mul (k t * D.deck t b), inv_smul_smul, ξ.shift_mul (k t) (D.deck t b), hv,
    ξ.shift_inv]
  abel

/-- The holonomy of a boundary is zero, when only the identity fixes two points and the vertices
of every tetrahedron are different. -/
theorem holonomy_eq_zero_of_mem_boundaries
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
    (hinj : ∀ t, Function.Injective (D.vertex t)) (hsign : ∀ f, Perm.sign (T.perm f) = -1) (φ :
        T.peripheralCycles)
    (hφ : φ.1 ∈ T.peripheralBoundaries) : D.holonomy ξ φ = 0 := by
  classical
  obtain ⟨u, hu⟩ := hφ
  let r : P × P → P × P := fun x =>
    (Quotient.mk (MulAction.orbitRel G (P × P)) x).out
  have hr : ∀ (g : G) x, r (g • x) = r x := fun g x =>
    congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x g)))
  have hex : ∀ x, ∃ g : G, g • x = r x := fun x =>
    MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G (P × P)) x)
  choose h hh using hex
  let c : T.Tet → Fin 4 → Fin 4 → G := fun t a c => h (D.vertex t a, D.vertex t c)
  let π : T.Tet → Fin 4 → Fin 4 → A := fun t a c' => ξ.shift (c t a c') (D.vertex t a)
  -- across a face the chosen elements differ by the deck transformation
  have key : ∀ f a c', a ≠ (T.side (f, false)).2 → c' ≠ (T.side (f, false)).2 → a ≠ c' →
      D.crossing ξ (T.side (f, false)).1 a (T.side (f, false)).2 =
        π (T.side (f, true)).1 (T.perm f a) (T.perm f c') - π (T.side (f, false)).1 a c' := by
    intro f a c' ha hc hac
    have va := D.vertex_neighbour (T.side (f, false)).1 _ a ha
    have vc := D.vertex_neighbour (T.side (f, false)).1 _ c' hc
    rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at va vc
    simp only [crossing, T.neighbourSide_side_false, T.gluingPerm_side_false]
    set g := D.deck (T.side (f, false)).1 (T.side (f, false)).2 with hg
    set x := D.vertex (T.side (f, true)).1 (T.perm f a)
    set y := D.vertex (T.side (f, true)).1 (T.perm f c')
    have e : c (T.side (f, false)).1 a c' * g = c (T.side (f, true)).1 (T.perm f a) (T.perm f c')
        := by
      have hxy : x ≠ y := (hinj _).ne ((T.perm f).injective.ne hac)
      have hgxy : g • (x, y) = (D.vertex (T.side (f, false)).1 a, D.vertex (T.side (f, false)).1
        c') := by
        rw [Prod.smul_mk, va, vc]
      have hp : (c (T.side (f, false)).1 a c' * g) • (x, y) = h (x, y) • (x, y) := by
        rw [hh, ← hr g (x, y), mul_smul, hgxy, hh]
      refine (inv_mul_eq_one.1 (hfree _ x y hxy ?_ ?_)).symm
      · rw [mul_smul, inv_smul_eq_iff]
        exact congrArg Prod.fst hp
      · rw [mul_smul, inv_smul_eq_iff]
        exact congrArg Prod.snd hp
    simp only [π, ← e, ξ.shift_mul]
    rw [va]
    abel
  let w : T.Tet → Fin 4 → Fin 4 → ℤ := T.vertexWeight u
  have hw : ∀ t a b, φ.1 t a b = T.sideFlux w t a b := fun t a b =>
    (congrFun (congrFun (congrFun hu t) a) b).symm
  -- the weighted potentials at the two ends of a side
  let F : T.Tet → Fin 4 → A := fun t b => ∑ σ : Perm (Fin 4) with Perm.sign σ = 1 ∧ σ 1 = b,
    (w t (σ 0) (σ 2) • π t (σ 0) (σ 2) - w t (σ 0) (σ 3) • π t (σ 0) (σ 3))
  have hF : ∀ t, ∑ b, F t b = 0 := fun t => by
    have e : ∑ b, F t b = ∑ σ : Perm (Fin 4) with Perm.sign σ = 1,
        (w t (σ 0) (σ 2) • π t (σ 0) (σ 2) - w t (σ 0) (σ 3) • π t (σ 0) (σ 3)) := by
      rw [← sum_fiberwise _ fun σ : Perm (Fin 4) => σ 1]
      simp only [F, filter_filter]
    rw [e, sum_sub_distrib, sub_eq_zero]
    refine sum_equiv (Equiv.mulRight (swap 2 3 * swap 1 2)) (by decide) fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Perm.mul_apply,
      show swap (2 : Fin 4) 3 (swap 1 2 0) = 0 by decide,
      show swap (2 : Fin 4) 3 (swap 1 2 3) = 2 by decide]
  have hsum : (0 : A) = ∑ f, (F (T.side (f, false)).1 (T.side (f, false)).2 +
      F (T.side (f, true)).1 (T.side (f, true)).2) := by
    rw [← sum_sides, sum_eq_zero fun t _ => hF t]
  rw [holonomy_apply, ← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun f _ => ?_) hsum.symm
  set t := (T.side (f, false)).1
  set b := (T.side (f, false)).2
  set t' := (T.side (f, true)).1
  have hs : Perm.sign (T.perm f) = -1 := hsign f
  have hF' : F t' (T.side (f, true)).2 = ∑ σ : Perm (Fin 4) with Perm.sign σ = 1 ∧ σ 1 = b,
      (w t' (T.perm f (σ 0)) (T.perm f (σ 3)) • π t' (T.perm f (σ 0)) (T.perm f (σ 3)) -
        w t' (T.perm f (σ 0)) (T.perm f (σ 2)) • π t' (T.perm f (σ 0)) (T.perm f (σ 2))) := by
    refine (sum_equiv ((Equiv.mulLeft (T.perm f)).trans (Equiv.mulRight (swap 2 3)))
      (fun σ => ?_) fun σ _ => ?_).symm
    · simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.coe_mulLeft,
        Equiv.coe_mulRight, Perm.sign_mul, hs, Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide),
        Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide, ← T.perm_apex f,
        EmbeddingLike.apply_eq_iff_eq]
      simp [b]
    · simp [show swap (2 : Fin 4) 3 0 = 0 by decide]
  have hκ : ∀ σ : Perm (Fin 4), Perm.sign σ = 1 → σ 1 = b →
      -(φ.1 t (σ 0) b • D.crossing ξ t (σ 0) b) =
        (w t (σ 0) (σ 2) • π t (σ 0) (σ 2) - w t (σ 0) (σ 3) • π t (σ 0) (σ 3)) +
          (w t' (T.perm f (σ 0)) (T.perm f (σ 3)) • π t' (T.perm f (σ 0)) (T.perm f (σ 3)) -
            w t' (T.perm f (σ 0)) (T.perm f (σ 2)) • π t' (T.perm f (σ 0)) (T.perm f (σ 2))) := by
    intro σ hσ h1
    have n : ∀ i j, i ≠ j → σ i ≠ σ j := fun i j hij => σ.injective.ne hij
    have hv : ∀ c', c' ≠ b → σ 0 ≠ c' → w t' (T.perm f (σ 0)) (T.perm f c') = w t (σ 0) c' := by
      intro c' hcb hac
      simp only [w, vertexWeight, ne_eq, hac, not_false_eq_true, dite_true,
        (T.perm f).injective.ne hac]
      refine congrArg u (Quot.sound ⟨f, rfl, ?_, hcb, rfl⟩).symm
      exact (n 0 1 (by decide)).trans_eq h1
    have h2 : σ 2 ≠ b := h1 ▸ n 2 1 (by decide)
    have h3 : σ 3 ≠ b := h1 ▸ n 3 1 (by decide)
    rw [hv _ h2 (n 0 2 (by decide)), hv _ h3 (n 0 3 (by decide)), hw t (σ 0) b, ← h1,
      sideFlux_eq w t σ hσ]
    rw [h1, sub_smul]
    nth_rw 1 [key f (σ 0) (σ 2) ((n 0 1 (by decide)).trans_eq h1) h2 (n 0 2 (by decide))]
    rw [key f (σ 0) (σ 3) ((n 0 1 (by decide)).trans_eq h1) h3 (n 0 3 (by decide)), smul_sub,
        smul_sub]
    abel
  rw [hF', ← sum_add_distrib, ← sum_neg_distrib]
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Perm (Fin 4), ∀ a, a ≠ b →
      Perm.sign (g a) = 1 ∧ g a 0 = a ∧ g a 1 = b :=
    ⟨fun a => if h : a ≠ b then (exists_even_ordering a b h).choose else 1,
      fun a h => by simpa [h] using (exists_even_ordering a b h).choose_spec⟩
  refine sum_bij' (fun a _ => g a) (fun σ _ => σ 0) (fun a ha => ?_) (fun σ hσ => ?_)
    (fun a ha => (hg a (mem_filter.1 ha).2).2.1) (fun σ hσ => ?_) fun a ha => ?_
  · exact mem_filter.2 ⟨mem_univ _, (hg a (mem_filter.1 ha).2).1, (hg a (mem_filter.1 ha).2).2.2⟩
  · obtain ⟨-, -, h1⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨mem_univ _, h1 ▸ σ.injective.ne (by decide)⟩
  · obtain ⟨-, hs', h1⟩ := mem_filter.1 hσ
    have hne : σ 0 ≠ b := h1 ▸ σ.injective.ne (by decide)
    exact eq_of_sign_eq_one _ σ (hg _ hne).1 hs' (hg _ hne).2.1 ((hg _ hne).2.2.trans h1.symm)
  · obtain ⟨hs', h0, h1⟩ := hg a (mem_filter.1 ha).2
    have := hκ (g a) hs' h1
    rwa [h0] at this ⊢

end Development

end SpineCalculus

end
