import Canon.Topology.Knot.Khovanov.Cube
import Canon.Topology.Knot.Khovanov.Cube.Widening.CheckOrientationBijective
import Canon.Topology.Knot.Khovanov.Cube.Widening.FurtherChecks2
import Canon.Topology.Knot.Khovanov.Cube.Widening.FurtherChecks3
import Canon.Lemmas.Khovanov.CubeFunctor
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the grading shift of a cube

The shifted cube `V{i}` of `CategoryTheory.CommCube.gradingShift`: its values and structure maps,
the cube constant at a module concentrated in one degree, and the laws `V{0} = V`,
`V{i}{j} = V{i + j}`.
-/

namespace CategoryTheory.CommCube.Sanity

open CategoryTheory Limits

universe u

variable {I : Type u} {R : Type} [CommRing R]

/-- The graded `R`-module with `R` in degree `d` and zero in every other degree. -/
noncomputable def single (R : Type) [CommRing R] (d : ℤ) : GradedObject ℤ (ModuleCat.{0} R) :=
  fun m => if m = d then ModuleCat.of R R else ModuleCat.of R PUnit

/-- The `I`-cube constant at a graded module `M`, all of whose structure maps are identities. -/
def constCube (I : Type u) (M : GradedObject ℤ (ModuleCat.{0} R)) :
    CommCube I (GradedObject ℤ (ModuleCat.{0} R)) :=
  (Functor.const (Finset I)).obj M

/-- The module `R` in degree `d` is zero exactly in the degrees other than `d`. -/
theorem isZero_single_iff [Nontrivial R] (d m : ℤ) : IsZero (single R d m) ↔ m ≠ d := by
  unfold single
  split_ifs with h
  · refine ⟨fun hz => ?_, fun hne => absurd h hne⟩
    have := ModuleCat.subsingleton_of_isZero hz
    exact absurd (Subsingleton.elim (1 : R) 0) one_ne_zero
  · exact ⟨fun _ => h, fun _ => ModuleCat.isZero_of_subsingleton _⟩

/-- The value of the shifted cube: `V{i}(L)_m = V(L)_{m - i}`. -/
theorem gradingShift_obj_apply (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) (i : ℤ)
    (L : Finset I) (m : ℤ) : (V.gradingShift i).obj L m = V.obj L (m - i) :=
  rfl

/-- The structure maps of `V{i}` are those of `V`, read between the shifted modules. -/
theorem gradingShift_map_apply (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) (i : ℤ)
    {L L' : Finset I} (f : L ⟶ L') (m : ℤ) : (V.gradingShift i).map f m = V.map f (m - i) :=
  rfl

/-- An element of degree `d` of `V(L)` has degree `d + i` in `V{i}(L)`. -/
theorem gradingShift_obj_add (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) (i : ℤ)
    (L : Finset I) (d : ℤ) : (V.gradingShift i).obj L (d + i) = V.obj L d :=
  congrArg (V.obj L) (add_sub_cancel_right d i)

/-- The convention behind `ψ : V → W{-i}` for a map `ψ` of degree `i`: the degree-`m` part of
`W{-i}(L)` is `W(L)_{m + i}`, where `ψ` sends `V(L)_m`. -/
theorem gradingShift_neg_obj_apply (W : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) (i : ℤ)
    (L : Finset I) (m : ℤ) : (W.gradingShift (-i)).obj L m = W.obj L (m + i) :=
  congrArg (W.obj L) (sub_neg_eq_add m i)

/-- Shifting by `0` changes nothing. -/
theorem gradingShift_zero (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R))) :
    V.gradingShift 0 = V := by
  unfold gradingShift
  rw [show (fun m : ℤ => m - 0) = id from funext sub_zero]
  rfl

/-- Shifts add: `V{i}{j} = V{i + j}`. -/
theorem gradingShift_gradingShift (V : CommCube I (GradedObject ℤ (ModuleCat.{0} R)))
    (i j : ℤ) : (V.gradingShift i).gradingShift j = V.gradingShift (i + j) := by
  unfold gradingShift
  rw [show (fun m : ℤ => m - (i + j)) = (fun m : ℤ => m - i) ∘ fun m : ℤ => m - j from
    funext fun m => by simp only [Function.comp_apply]; ring]
  rfl

/-- The cube constant at `R` in degree `d`, shifted by `i`, is at every vertex the module `R`
in degree `d + i`: the shift moves degrees up by `i`. -/
theorem isZero_gradingShift_constCube_single_iff [Nontrivial R] (d i m : ℤ) (L : Finset I) :
    IsZero (((constCube I (single R d)).gradingShift i).obj L m) ↔ m ≠ d + i := by
  show IsZero (single R d (m - i)) ↔ _
  rw [isZero_single_iff]
  constructor
  · intro h h'
    exact h (by rw [h']; ring)
  · intro h h'
    exact h (by rw [← h']; ring)

/-- A value: `ℤ` in degree `1`, shifted by `2`, is nonzero in degree `3`. -/
theorem not_isZero_gradingShift_two_obj_three :
    ¬IsZero (((constCube PUnit.{1} (single ℤ 1)).gradingShift 2).obj ∅ 3) := by
  rw [isZero_gradingShift_constCube_single_iff]
  decide

/-- A value: `ℤ` in degree `1`, shifted by `2`, is zero in degree `-1`, where the shift by `-2`
would put it. -/
theorem isZero_gradingShift_two_obj_neg_one :
    IsZero (((constCube PUnit.{1} (single ℤ 1)).gradingShift 2).obj ∅ (-1)) := by
  rw [isZero_gradingShift_constCube_single_iff]
  decide

/-- A shift by a nonzero integer is not the identity: the cube at `ℤ` in degree `1` differs from
its shift by `2`. -/
theorem gradingShift_two_ne :
    (constCube PUnit.{1} (single ℤ 1)).gradingShift 2 ≠ constCube PUnit.{1} (single ℤ 1) := by
  intro h
  have h3 := not_isZero_gradingShift_two_obj_three
  rw [h] at h3
  exact h3 ((isZero_single_iff (R := ℤ) 1 3).2 (by decide))

end CategoryTheory.CommCube.Sanity

/-!
# Tests for the map of orientation modules

The map `E(L) → E(L ∪ {a})` of `Khovanov.orientationMap`: its value on the class of an ordering,
that it is an isomorphism, that the square for two new elements anticommutes, and that `E(L)` is
free of rank one.
-/

namespace Khovanov.OrientationSanity

open Khovanov

universe u v

section General

variable (k : Type u) [CommRing k] {I : Type v} [DecidableEq I]

/-- The value on generators: the class of an ordering `x` of `L` goes to the class of the
ordering of `L ∪ {a}` that lists `x` and then `a` as its last element. -/
theorem orientationMap_mk_single (L : Finset I) (a : I) (ha : a ∉ L) (x : TotalOrdering L)
    (y : TotalOrdering (insert a L)) (hy : y.1 = x.1 ++ [a]) (r : k) :
    orientationMap k L a ha (Submodule.Quotient.mk (Finsupp.single x r)) =
      Submodule.Quotient.mk (Finsupp.single y r) := by
  rw [Khovanov.OrientationBijective.orientationMap_mk_single]
  have hxy : x.append ha = y := Subtype.ext hy.symm
  rw [hxy]

/-- The same value through the ordering that lists `a` first: the two differ by the sign
`(-1) ^ |L|` of moving `a` across the `|L|` elements of `x`. -/
theorem orientationMap_mk_single_cons (L : Finset I) (a : I) (ha : a ∉ L) (x : TotalOrdering L)
    (y : TotalOrdering (insert a L)) (hy : y.1 = a :: x.1) :
    orientationMap k L a ha (Submodule.Quotient.mk (Finsupp.single x 1)) =
      (-1 : k) ^ L.card • Submodule.Quotient.mk (Finsupp.single y 1) :=
  Khovanov.orientationMap_mk_eq_cons k L a ha x y hy

/-- The map `E(L) → E(L ∪ {a})` is an isomorphism. -/
theorem orientationMap_bijective (L : Finset I) (a : I) (ha : a ∉ L) :
    Function.Bijective (orientationMap k L a ha) :=
  Khovanov.orientationMap_bijective k L a ha

/-- In `E(L)` two orderings that differ by a swap of neighbours are negatives of each other. -/
theorem mk_single_swap (L : Finset I) (x y : TotalOrdering L) (l₁ l₂ : List I) (u w : I)
    (hx : x.1 = l₁ ++ u :: w :: l₂) (hy : y.1 = l₁ ++ w :: u :: l₂) (r : k) :
    (Submodule.Quotient.mk (Finsupp.single x r) : OrientationModule k L) =
      -Submodule.Quotient.mk (Finsupp.single y r) := by
  rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  simpa only [smul_add, Finsupp.smul_single_one] using Submodule.smul_mem _ r
    (Submodule.subset_span (R := k) (s := orientationRel k L) ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩)

/-- The square of the maps for two new elements `a ≠ b` anticommutes: going through
`E(L ∪ {a})` is the negative of going through `E(L ∪ {b})`, the two targets
`E(L ∪ {a} ∪ {b})` and `E(L ∪ {b} ∪ {a})` being the same module. -/
theorem orientationMap_anticomm (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L) (v : OrientationModule k L) :
    orientationMap k (insert a L) b hab (orientationMap k L a ha v) =
      -cast (congrArg (OrientationModule k) (Finset.insert_comm a b L))
        (orientationMap k (insert b L) a hba (orientationMap k L b hb v)) := by
  have c0 : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂),
      cast (congrArg (OrientationModule k) h) (0 : OrientationModule k L₁) = 0 := by
    intro _ _ h; subst h; rfl
  have cadd : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂) (p q : OrientationModule k L₁),
      cast (congrArg (OrientationModule k) h) (p + q) =
        cast (congrArg (OrientationModule k) h) p + cast (congrArg (OrientationModule k) h) q := by
    intro _ _ h _ _; subst h; rfl
  have cmk : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂) (x : TotalOrdering L₁) (r : k),
      cast (congrArg (OrientationModule k) h)
        (Submodule.Quotient.mk (Finsupp.single x r) : OrientationModule k L₁) =
      Submodule.Quotient.mk (Finsupp.single ⟨x.1, h ▸ x.2⟩ r) := by
    intro _ _ h _ _; subst h; rfl
  induction v using Submodule.Quotient.induction_on with
  | _ f =>
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero, map_zero,
        c0 _ _ (Finset.insert_comm a b L), neg_zero]
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add,
        cadd _ _ (Finset.insert_comm a b L), neg_add, hf, hg]
    | single x r =>
      rw [Khovanov.OrientationBijective.orientationMap_mk_single,
        Khovanov.OrientationBijective.orientationMap_mk_single,
        Khovanov.OrientationBijective.orientationMap_mk_single,
        Khovanov.OrientationBijective.orientationMap_mk_single,
        cmk _ _ (Finset.insert_comm a b L)]
      exact mk_single_swap k _ _ _ x.1 [] a b
        (by simp only [TotalOrdering.append, List.append_assoc, List.cons_append,
          List.nil_append])
        (by simp only [TotalOrdering.append, List.append_assoc, List.cons_append,
          List.nil_append]) r

/-- The module `E(∅)` has no relations. -/
theorem orientationRel_empty : orientationRel k (∅ : Finset I) = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, y, l₁, l₂, u, w, hx, hy, rfl⟩
  have hu : u ∈ x.1.toFinset := by
    rw [hx]
    simp
  rw [x.2.2] at hu
  exact absurd hu (Finset.notMem_empty u)

/-- `E(L)` is free of rank one. -/
theorem nonempty_linearEquiv (L : Finset I) : Nonempty (OrientationModule k L ≃ₗ[k] k) := by
  induction L using Finset.induction_on with
  | empty =>
    have : Subsingleton (TotalOrdering (∅ : Finset I)) :=
      ⟨fun x y => Subtype.ext (((List.toFinset_eq_empty_iff _).1 x.2.2).trans
        ((List.toFinset_eq_empty_iff _).1 y.2.2).symm)⟩
    exact ⟨(Submodule.quotEquivOfEqBot _ (by
      rw [orientationRel_empty, Submodule.span_empty])).trans
        (Finsupp.uniqueLinearEquiv k k (⟨[], List.nodup_nil, rfl⟩ : TotalOrdering (∅ : Finset I)))⟩
  | insert a L ha ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(LinearEquiv.ofBijective (orientationMap k L a ha)
      (orientationMap_bijective k L a ha)).symm.trans e⟩

/-- The class of any one ordering is a basis of `E(L)`: every element is a unique multiple of
it. -/
theorem existsUnique_smul_mk_single (L : Finset I) (x : TotalOrdering L)
    (v : OrientationModule k L) :
    ∃! c : k, v = c • Submodule.Quotient.mk (Finsupp.single x 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv k L
  have gen : ∀ v : OrientationModule k L,
      ∃ c : k, v = c • Submodule.Quotient.mk (Finsupp.single x 1) := by
    intro v
    induction v using Submodule.Quotient.induction_on with
    | _ f =>
      induction f using Finsupp.induction_linear with
      | zero => exact ⟨0, by rw [zero_smul, Submodule.Quotient.mk_zero]⟩
      | add f g hf hg =>
        obtain ⟨c, hc⟩ := hf
        obtain ⟨c', hc'⟩ := hg
        exact ⟨c + c', by rw [Submodule.Quotient.mk_add, hc, hc', add_smul]⟩
      | single y r =>
        refine ⟨r * (-1 : k) ^ TotalOrdering.parity x y, ?_⟩
        rw [mul_smul, ← Khovanov.orientationModule_mk_eq_sign_smul k x y,
          ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  obtain ⟨c₀, hc₀⟩ := gen (e.symm 1)
  have hu : c₀ * e (Submodule.Quotient.mk (Finsupp.single x 1)) = 1 := by
    have := congrArg e hc₀
    rw [e.apply_symm_apply, map_smul, smul_eq_mul] at this
    exact this.symm
  obtain ⟨c, hc⟩ := gen v
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h := congrArg e (hc'.symm.trans hc)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  calc c' = c' * (c₀ * e (Submodule.Quotient.mk (Finsupp.single x 1))) := by rw [hu, mul_one]
    _ = c * (c₀ * e (Submodule.Quotient.mk (Finsupp.single x 1))) := by
      linear_combination c₀ * h
    _ = c := by rw [hu, mul_one]

/-- Over a nontrivial ring the map is not zero. -/
theorem orientationMap_ne_zero [Nontrivial k] (L : Finset I) (a : I) (ha : a ∉ L) :
    orientationMap k L a ha ≠ 0 := by
  intro h
  obtain ⟨e⟩ := nonempty_linearEquiv k (insert a L)
  obtain ⟨v, hv⟩ := (orientationMap_bijective k L a ha).2 (e.symm 1)
  rw [h, LinearMap.zero_apply] at hv
  have := congrArg e hv
  rw [map_zero, e.apply_symm_apply] at this
  exact zero_ne_one this

/-- The image of the class of an ordering `x` of `L` under the map, compared with the class of any
ordering `y` of `L ∪ {a}`: the sign is the parity of the permutation from `y` to `x` followed by
`a`. -/
theorem orientationMap_mk_single_parity (L : Finset I) (a : I) (ha : a ∉ L) (x : TotalOrdering L)
    (y : TotalOrdering (insert a L)) :
    orientationMap k L a ha (Submodule.Quotient.mk (Finsupp.single x 1)) =
      (-1 : k) ^ TotalOrdering.parity y (x.append ha) •
        Submodule.Quotient.mk (Finsupp.single y 1) :=
  (Khovanov.OrientationBijective.orientationMap_mk_single k L a ha x 1).trans
    (Khovanov.orientationModule_mk_eq_sign_smul k y (x.append ha))

/-- Both orientation modules are free of rank one, with bases that correspond under the map: the
class of any ordering `x` of `L` and the class of `x` followed by `a`. -/
theorem orientationMap_free_rankOne (L : Finset I) (a : I) (ha : a ∉ L) :
    ∃ (e : OrientationModule k L ≃ₗ[k] k) (e' : OrientationModule k (insert a L) ≃ₗ[k] k),
      ∀ v, e' (orientationMap k L a ha v) = e v := by
  obtain ⟨e⟩ := nonempty_linearEquiv k L
  let f := LinearEquiv.ofBijective (orientationMap k L a ha) (orientationMap_bijective k L a ha)
  exact ⟨e, f.symm.trans e, fun v => congrArg e (f.symm_apply_apply v)⟩

end General

/-- A value over `ℤ`: for `L = {0}` and `a = 1` the class of the ordering `(0)` goes to the class
of `(0, 1)`, which is not the class of `(1, 0)`. -/
theorem orientationMap_zero_one :
    orientationMap ℤ ({0} : Finset (Fin 2)) 1 (by decide)
        (Submodule.Quotient.mk (Finsupp.single ⟨[0], by decide⟩ 1)) =
      Submodule.Quotient.mk (Finsupp.single ⟨[0, 1], by decide⟩ 1) ∧
    orientationMap ℤ ({0} : Finset (Fin 2)) 1 (by decide)
        (Submodule.Quotient.mk (Finsupp.single ⟨[0], by decide⟩ 1)) ≠
      Submodule.Quotient.mk (Finsupp.single ⟨[1, 0], by decide⟩ 1) := by
  have h1 := orientationMap_mk_single ℤ ({0} : Finset (Fin 2)) 1 (by decide)
    ⟨[0], by decide⟩ ⟨[0, 1], by decide⟩ rfl 1
  refine ⟨h1, fun h2 => ?_⟩
  have hs := mk_single_swap ℤ (insert 1 ({0} : Finset (Fin 2))) ⟨[0, 1], by decide⟩
    ⟨[1, 0], by decide⟩ [] [] 0 1 rfl rfl 1
  have h3 : (2 : ℤ) • (Submodule.Quotient.mk (Finsupp.single ⟨[1, 0], by decide⟩ 1) :
      OrientationModule ℤ (insert 1 ({0} : Finset (Fin 2)))) =
      (0 : ℤ) • Submodule.Quotient.mk (Finsupp.single ⟨[1, 0], by decide⟩ 1) := by
    rw [zero_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, hs, neg_add_cancel]
  have hu := (existsUnique_smul_mk_single ℤ (insert 1 ({0} : Finset (Fin 2)))
    ⟨[1, 0], by decide⟩ ((2 : ℤ) • Submodule.Quotient.mk (Finsupp.single ⟨[1, 0], by decide⟩ 1))).unique
    rfl h3
  exact two_ne_zero hu

/-- A value over `ℤ` that needs a swap away from the front: for `L = {0, 1}` and `a = 2` the class
of `(0, 1)` goes to minus the class of `(0, 2, 1)`. -/
theorem orientationMap_last_swap :
    orientationMap ℤ ({0, 1} : Finset (Fin 3)) 2 (by decide)
        (Submodule.Quotient.mk (Finsupp.single ⟨[0, 1], by decide⟩ 1)) =
      -Submodule.Quotient.mk (Finsupp.single ⟨[0, 2, 1], by decide⟩ 1) :=
  (orientationMap_mk_single ℤ ({0, 1} : Finset (Fin 3)) 2 (by decide) ⟨[0, 1], by decide⟩
    ⟨[0, 1, 2], by decide⟩ rfl 1).trans
    (mk_single_swap ℤ _ ⟨[0, 1, 2], by decide⟩ ⟨[0, 2, 1], by decide⟩ [0] [] 1 2 rfl rfl 1)

end Khovanov.OrientationSanity

namespace CategoryTheory.Cube.Sanity

open CategoryTheory

/-- An edge `(L, a)` of `r(I)` runs from `L` to the disjoint union `La = L ⊔ {a}`, which has
one element more than `L`; a pair with `a ∈ L` is not an edge, and then `La = L`. -/
theorem mem_edges_iff_card_insert {I : Type*} [DecidableEq I] (L : Finset I) (a : I) :
    (L, a) ∈ Cube.edges I ↔ (insert a L).card = L.card + 1 := by
  constructor
  · intro h
    exact Finset.card_insert_of_notMem h
  · intro h ha
    rw [Finset.insert_eq_of_mem ha] at h
    exact Nat.succ_ne_self _ h.symm

/-- The edges of `r(I)` are the covering pairs of subsets: when `L ⊆ L'` and `L'` has one element
more than `L`, there is exactly one `a` with `(L, a) ∈ r(I)` and `La = L'`. -/
theorem existsUnique_edge {I : Type*} [DecidableEq I] {L L' : Finset I} (h : L ⊆ L')
    (hc : L'.card = L.card + 1) : ∃! a, (L, a) ∈ Cube.edges I ∧ insert a L = L' := by
  have h1 : (L' \ L).card = 1 := by
    rw [Finset.card_sdiff_of_subset h]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have haL : a ∈ L' \ L := by
    rw [ha]
    exact Finset.mem_singleton_self a
  rw [Finset.mem_sdiff] at haL
  have hins : insert a L = L' := by
    rw [← Finset.sdiff_union_of_subset h, ha, Finset.insert_eq]
  refine ⟨a, ⟨haL.2, hins⟩, ?_⟩
  rintro b ⟨hb, hb'⟩
  have hb2 : b ∈ L' \ L := by
    rw [Finset.mem_sdiff]
    exact ⟨hb' ▸ Finset.mem_insert_self b L, hb⟩
  rw [ha] at hb2
  exact Finset.mem_singleton.1 hb2

/-- The empty subset is the source of an edge in every direction `a`. -/
theorem empty_mem_edges {I : Type*} (a : I) : (∅, a) ∈ Cube.edges I :=
  Finset.notMem_empty a

/-- Something that fails: a pair `(L, a)` with `a ∈ L` is not in `r(I)`. -/
theorem notMem_edges_of_mem {I : Type*} {L : Finset I} {a : I} (h : a ∈ L) :
    (L, a) ∉ Cube.edges I :=
  fun h' => h' h

/-- The number of elements of `r(I)` for a set `I` with `n` elements is `n 2ⁿ⁻¹`, the number of
edges of the `n`-dimensional cube: each of the `n` elements `a` goes with the `2ⁿ⁻¹` subsets of
`I` that miss it. -/
theorem card_edges (I : Type*) [Fintype I] :
    Nat.card (Cube.edges I) = Fintype.card I * 2 ^ (Fintype.card I - 1) := by
  classical
  have e : Cube.edges I ≃ Σ a : I, {L : Finset I // a ∉ L} :=
    ⟨fun p => ⟨p.1.2, p.1.1, p.2⟩, fun q => ⟨(q.2.1, q.1), q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hcard : ∀ a : I, Fintype.card {L : Finset I // a ∉ L} = 2 ^ (Fintype.card I - 1) := by
    intro a
    rw [Fintype.card_subtype]
    have hf : (Finset.univ.filter fun L : Finset I => a ∉ L) = (Finset.univ.erase a).powerset := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_erase, Finset.subset_univ]
    rw [hf, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun a _ => hcard a, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The value at a two-element set: `r({0, 1})` has the four elements `(∅, 0)`, `(∅, 1)`,
`({0}, 1)`, `({1}, 0)`, the edges of a square. -/
theorem edges_fin_two :
    Cube.edges (Fin 2) = {(∅, 0), (∅, 1), ({0}, 1), ({1}, 0)} := by
  have h : ∀ p : Finset (Fin 2) × Fin 2, p.2 ∉ p.1 ↔
      p ∈ ({(∅, 0), (∅, 1), ({0}, 1), ({1}, 0)} : Finset (Finset (Fin 2) × Fin 2)) := by
    decide
  ext p
  have hp := h p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  exact hp

/-- For the empty set `I` there is no edge: `r(∅) = ∅`. -/
theorem edges_of_isEmpty (I : Type*) [IsEmpty I] : Cube.edges I = ∅ :=
  Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2

end CategoryTheory.Cube.Sanity

/-!
# Tests for commutative cubes

A commutative `I`-cube over `B` in the form `CategoryTheory.CommCube I B`, a functor from the
finite subsets of `I`, ordered by inclusion, to `B`: its structure maps
`CategoryTheory.CommCube.structureMap` and their commuting squares, the passage to and from the
form of the source (objects, a map for every subset and every element outside it, commuting
squares), a numerical square, and two transpositions that are the structure maps of no cube.
-/

namespace CategoryTheory.CommCube.FunctorSanity

open CategoryTheory

universe u v w

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B]

/-- Every square of structure maps commutes: adding `a` and then `b` to `L` is adding `b` and
then `a`, the objects at `L ∪ {a} ∪ {b}` and at `L ∪ {b} ∪ {a}` being the same. -/
theorem structureMap_comm (V : CommCube I B) (L : Finset I) (a b : I) :
    V.structureMap L a ≫ V.structureMap (insert a L) b =
      V.structureMap L b ≫ V.structureMap (insert b L) a ≫
        eqToHom (congrArg V.obj (Finset.insert_comm a b L)) := by
  rw [← eqToHom_map V (Finset.insert_comm a b L)]
  simp only [structureMap, ← Functor.map_comp]
  exact congrArg V.map (Subsingleton.elim _ _)

/-- Outside the source's domain: for an element `a` of `L`, where `L ∪ {a}` is `L`, the structure
map is the identity of `V(L)`. -/
theorem structureMap_of_mem (V : CommCube I B) (L : Finset I) (a : I) (ha : a ∈ L) :
    V.structureMap L a = eqToHom (congrArg V.obj (Finset.insert_eq_of_mem ha).symm) := by
  rw [← eqToHom_map V (Finset.insert_eq_of_mem ha).symm]
  exact congrArg V.map (Subsingleton.elim _ _)

/-- A functor on the finite subsets gives a cube in the form of the source, with objects `V(L)`,
a map `V(L) ⟶ V(L ∪ {a})` for every `a` outside `L` and commuting squares: its objects are those
of the functor and its maps are the structure maps. -/
theorem ofFunctor_eq_structureMap (V : CommCube I B) (L : Finset I) (a : I) (ha : a ∉ L) :
    (KhovanovB.CommutativeCube.ofFunctor V).obj = V.obj ∧
      (KhovanovB.CommutativeCube.ofFunctor V).map L a ha = V.structureMap L a :=
  ⟨rfl, rfl⟩

/-- The notion of the source given back: every family of objects and maps with commuting squares
is the family of objects and structure maps of exactly one functor on the finite subsets. -/
theorem ofFunctor_bijective :
    Function.Bijective
      (KhovanovB.CommutativeCube.ofFunctor : CommCube I B → KhovanovB.CommutativeCube I B) :=
  (KhovanovB.CommutativeCube.equivFunctor (I := I) (B := B)).symm.bijective

/-- An example: the square over the one object of the multiplicative monoid `ℕ` whose edges in
the direction `0` are the number `2` and whose edges in the direction `1` are the number `3`. -/
noncomputable def numSquare : CommCube (Fin 2) (SingleObj ℕ) :=
  KhovanovB.CommutativeCube.toFunctor
    ⟨fun _ => SingleObj.star ℕ,
      fun _ a _ => ((if a = 0 then 2 else 3 : ℕ) : SingleObj.star ℕ ⟶ _),
      fun _ _ _ _ _ _ _ => by
        simp only [eqToHom_refl, Category.comp_id, SingleObj.comp_as_mul]
        split_ifs <;> rfl⟩

/-- The structure maps of the numerical square: `2` in the direction `0` and `3` in the direction
`1`, from the empty set and from the other singleton alike. -/
theorem numSquare_structureMap :
    @Eq ℕ (numSquare.structureMap ∅ 0) 2 ∧ @Eq ℕ (numSquare.structureMap {1} 0) 2 ∧
      @Eq ℕ (numSquare.structureMap ∅ 1) 3 ∧ @Eq ℕ (numSquare.structureMap {0} 1) 3 :=
  ⟨KhovanovB.CommutativeCube.toFunctor_map_homOfLE _ ∅ 0 (by decide),
    KhovanovB.CommutativeCube.toFunctor_map_homOfLE _ {1} 0 (by decide),
    KhovanovB.CommutativeCube.toFunctor_map_homOfLE _ ∅ 1 (by decide),
    KhovanovB.CommutativeCube.toFunctor_map_homOfLE _ {0} 1 (by decide)⟩

/-- Around the numerical square both composites from the empty set to the whole set are `6`. -/
theorem numSquare_comp :
    @Eq ℕ (numSquare.structureMap ∅ 0 ≫ numSquare.structureMap {0} 1) 6 ∧
      @Eq ℕ (numSquare.structureMap ∅ 1 ≫ numSquare.structureMap {1} 0) 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := numSquare_structureMap
  constructor
  · rw [SingleObj.comp_as_mul, h1]
    exact congrArg (· * 2) h4
  · rw [SingleObj.comp_as_mul, h3]
    exact congrArg (· * 3) h2

/-- Two transpositions that do not commute are not the structure maps of a cube: no cube over the
group of permutations of three points, seen as a category with one object, has the transposition
`(0 1)` as its structure maps in the direction `0` and `(1 2)` in the direction `1`. -/
theorem not_exists_commCube_swap :
    ¬ ∃ V : CommCube (Fin 2) (SingleObj (Equiv.Perm (Fin 3))),
      (∀ L, @Eq (Equiv.Perm (Fin 3)) (V.structureMap L 0) (Equiv.swap 0 1)) ∧
        ∀ L, @Eq (Equiv.Perm (Fin 3)) (V.structureMap L 1) (Equiv.swap 1 2) := by
  rintro ⟨V, h0, h1⟩
  have h := structureMap_comm V ∅ 0 1
  have e : ∀ {x y : SingleObj (Equiv.Perm (Fin 3))} (h : x = y),
      @Eq (Equiv.Perm (Fin 3)) (eqToHom h) 1 := by
    intro x y h; subst h; rfl
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, h0, h1, h0, h1, e] at h
  have h' : @Eq (Equiv.Perm (Fin 3)) (Equiv.swap 1 2 * Equiv.swap 0 1)
      (1 * Equiv.swap 0 1 * Equiv.swap 1 2) := h
  exact absurd h' (by decide)

/-- The cube over the one object of the additive monoid `ℕ`, written multiplicatively, whose map
along an inclusion `L ⊆ L'` is the number `|L'| - |L|` of elements added. -/
def cardCube : CommCube (Fin 2) (SingleObj (Multiplicative ℕ)) where
  obj _ := SingleObj.star _
  map {L L'} _ := (Multiplicative.ofAdd (L'.card - L.card) : Multiplicative ℕ)
  map_id L := by
    show Multiplicative.ofAdd (L.card - L.card) = (1 : Multiplicative ℕ)
    rw [Nat.sub_self, ofAdd_zero]
  map_comp {L M N} f g := by
    have h1 := Finset.card_le_card (leOfHom f)
    have h2 := Finset.card_le_card (leOfHom g)
    show Multiplicative.ofAdd (N.card - L.card) =
      Multiplicative.ofAdd (N.card - M.card) * Multiplicative.ofAdd (M.card - L.card)
    rw [← ofAdd_add]
    congr 1
    omega

/-- The structure map of the counting cube at an element outside the subset adds one element. -/
theorem cardCube_structureMap :
    @Eq (Multiplicative ℕ) (cardCube.structureMap ∅ 0) (Multiplicative.ofAdd 1) := by
  rfl

end CategoryTheory.CommCube.FunctorSanity
