/-
Tests for the planar algebra of tensors.
-/
import Canon.Published.PlanarAlgebra.Tensor
import Mathlib

/-!
# Tests for the planar algebra of tensors

* A labelled tangle presents its state sum, and the box labelled by a tensor presents this tensor.
* The partition function of a network is its state sum, for both shadings of the outer region; it is
  the dimension of the vector space at a closed loop.
* The planar algebra of tensors is spherical. It is a planar algebra in the strict sense if and only
  if the dimension of the vector space is not zero in the field.
* With tensors whose entries are `0` and `1` the partition function counts colourings of the edges
  of a network.
-/

namespace Published.PlanarAlgebra

namespace TensorSanity

open PlanarAlgebraB

universe v w

variable (K : Type v) (I : Type w) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The labels are the tensors themselves. -/
abbrev Tensors (k : ℕ) : Type (max v w) := Matrix (Fin k → I) (Fin k → I) K

section CommRing

variable [CommRing K]

/-- Property. A labelled tangle presents its state sum. -/
theorem tensorPlanarAlgebra_of {k : ℕ} (T : TangleB (Tensors K I) false k k) :
    (tensorPlanarAlgebra K I).toFun k (MonoidAlgebra.of K _ T) = tangleTensor (fun _ x => x) T :=
  tensorHom_of _ T

/-- Value. The box labelled by a tensor presents this tensor. -/
theorem tensorPlanarAlgebra_box {k : ℕ} (x : Tensors K I k) :
    (tensorPlanarAlgebra K I).toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x :=
  (tensorPlanarAlgebra_of K I _).trans (tangleTensor_box (L := Tensors K I) (fun _ x => x) x)

/-- Property. The partition function of a network is the sum over all its states of the products of
the entries of its tensors, for both shadings of the outer region. -/
theorem tensorPlanarAlgebra_partitionFunction (s : Bool) (N : TangleB (Tensors K I) s 0 0)
    (x : Fin 0 → I) :
    (tensorPlanarAlgebra K I).partitionFunction s (MonoidAlgebra.of K _ N) =
      tangleTensor (fun _ x => x) N x x := by
  cases s with
  | false =>
    have h (c : K) : algebraMap K (Tensors K I 0) c =
        (tensorPlanarAlgebra K I).toFun 0 (MonoidAlgebra.of K _ N) ↔
          c = tangleTensor (fun _ x => x) N x x := by
      rw [tensorPlanarAlgebra_of, ← Matrix.ext_iff, Algebra.algebraMap_eq_smul_one]
      simp [Unique.forall_iff, Unique.uniq _ x]
    have h' : ∃! c : K, algebraMap K (Tensors K I 0) c =
        (tensorPlanarAlgebra K I).toFun 0 (MonoidAlgebra.of K _ N) :=
      ⟨_, (h _).2 rfl, fun c hc => (h c).1 hc⟩
    rw [Presentation.partitionFunction, dif_pos h']
    exact (h _).1 h'.exists.choose_spec
  | true =>
    have h (c : K) : algebraMap K (Tensors K I 1) c =
        (tensorPlanarAlgebra K I).toFun 1
          (MonoidAlgebra.mapDomain TangleB.addStrandLeft (MonoidAlgebra.of K _ N)) ↔
          c = tangleTensor (fun _ x => x) N x x := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply,
        tensorPlanarAlgebra_of, ← Matrix.ext_iff, Algebra.algebraMap_eq_smul_one]
      obtain ⟨i⟩ := ‹Nonempty I›
      refine ⟨fun h => ?_, fun h y z => ?_⟩
      · have := h (fun _ => i) fun _ => i
        rw [tangleTensor_addStrandLeft] at this
        simpa [Subsingleton.elim _ x] using this
      · rw [tangleTensor_addStrandLeft, Subsingleton.elim (Fin.tail y) x,
          Subsingleton.elim (Fin.tail z) x, ← h]
        have hyz : y = z ↔ y 0 = z 0 :=
          ⟨fun h => h ▸ rfl, fun h => funext fun j => by rwa [Subsingleton.elim j 0]⟩
        simp [Matrix.one_apply, hyz]
    have h' : ∃! c : K, algebraMap K (Tensors K I 1) c =
        (tensorPlanarAlgebra K I).toFun 1
          (MonoidAlgebra.mapDomain TangleB.addStrandLeft (MonoidAlgebra.of K _ N)) :=
      ⟨_, (h _).2 rfl, fun c hc => (h c).1 hc⟩
    rw [Presentation.partitionFunction, dif_pos h']
    exact (h _).1 h'.exists.choose_spec

/-- Value. The partition function of a closed loop is the dimension of the vector space. -/
theorem tensorPlanarAlgebra_loop (s : Bool) :
    (tensorPlanarAlgebra K I).partitionFunction s
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB (Tensors K I) s 1 1))) =
        Fintype.card I := by
  have x : Fin 0 → I := Fin.elim0
  rw [tensorPlanarAlgebra_partitionFunction K I s _ x, tangleTensor_closeRight]
  refine (Finset.sum_congr rfl fun i _ => if_pos rfl).trans ?_
  simp

/-- Property. The planar algebra of tensors is spherical. -/
theorem tensorPlanarAlgebra_isSpherical : (tensorPlanarAlgebra K I).IsSpherical := by
  intro s T
  have x : Fin 0 → I := Fin.elim0
  rw [tensorPlanarAlgebra_partitionFunction K I _ _ x,
    tensorPlanarAlgebra_partitionFunction K I _ _ x, tangleTensor_closeRight,
    tangleTensor_closeLeft]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Fin.snoc x i : Fin (0 + 1) → I) = Fin.cons i x :=
    funext fun j => by fin_cases j; rfl
  rw [e]

omit [Nonempty I] in
/-- Property. Tensors of a level are included into the next as the tensor product with an identity:
the last upper and the last lower index agree. -/
theorem tensorPlanarAlgebra_incl {k : ℕ} (B : Tensors K I k) (x y : Fin k → I) (i j : I) :
    addIndex K I k B (Fin.snoc x i : Fin (k + 1) → I) (Fin.snoc y j : Fin (k + 1) → I) =
      if i = j then B x y else 0 := by
  simp [addIndex]

end CommRing

section Straight

open Presentation

variable {K I} [CommRing K] {L : ℕ → Type*} (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

omit [Nonempty I] in
/-- The index of a string that no slice touches can be replaced by another one. -/
theorem wordOp_passWord {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b) {p p' : ℕ}
    (hp : straight.passWord w p = some p') {f f' : List I → K} {c c' : I}
    (hf : ∀ u v : List I, u.length = p' → f' (u ++ c' :: v) = f (u ++ c :: v)) {u v : List I}
    (hu : u.length = p) (ha : (u ++ c :: v).length = a) :
    wordOp A w f' (u ++ c' :: v) = wordOp A w f (u ++ c :: v) := by
  induction w generalizing a p u v with
  | nil =>
    obtain rfl : p = p' := by simpa [straight.passWord] using hp
    exact hf u v hu
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    have htop := hg.pos_add_top_le
    rw [straight.passWord, straight.pass] at hp
    rw [wordOp_cons, wordOp_cons]
    split_ifs at hp with h₁ h₂
    · have hv : g.pos - p - 1 + g.top ≤ v.length := by
        simp only [List.length_append, List.length_cons] at ha
        omega
      obtain ⟨v, x, q, hv, rfl⟩ := exists_eq_append hv
      have e (c : I) (y : List I) : u ++ c :: (v ++ y ++ q) = u ++ c :: v ++ y ++ q := by simp
      have hl (c : I) : (u ++ c :: v).length = g.pos := by
        simp only [List.length_append, List.length_cons]
        omega
      rw [e, e, sliceOp_append A g _ (hl c'), sliceOp_append A g _ (hl c)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← e, ← e, ih hw hp hu]
      rw [e] at ha ⊢
      exact length_of_fits y ha
    · obtain ⟨u, x, u', hu', rfl⟩ := exists_eq_append (hu ▸ h₂)
      have e (c : I) (y : List I) : u ++ y ++ u' ++ c :: v = u ++ y ++ (u' ++ c :: v) := by simp
      rw [e, e, sliceOp_append A g _ hu', sliceOp_append A g _ hu']
      refine Finset.sum_congr rfl fun y _ => ?_
      have hl : (u ++ List.ofFn y ++ u').length = p + g.bot - g.top := by
        simp only [List.length_append, List.length_ofFn] at hu ⊢
        omega
      rw [← e, ← e, ih hw hp hl]
      rw [e] at ha ⊢
      exact length_of_fits y ha
    · simp at hp

omit [Nonempty I] in
/-- The tensor of a tangle on one string whose string is straight is a multiple of the identity. -/
theorem tangleTensor_straight {w : List (Slice L)} (hw : Valid false 1 w 1)
    (hp : straight.passWord w 0 = some 0) (i : I) :
    tangleTensor A (TangleB.ofWord w hw) =
      tangleTensor A (TangleB.ofWord w hw) (fun _ => i) (fun _ => i) • 1 := by
  ext x y
  have hx (z : Fin 1 → I) : List.ofFn z = [z 0] := by simp
  have h (f f' : List I → K) (c c' : I) (hf : ∀ v, f' (c' :: v) = f (c :: v)) :
      wordOp A w f' [c'] = wordOp A w f [c] :=
    wordOp_passWord A hw hp (u := []) (v := []) (c := c) (c' := c')
      (fun u v hu => by rw [List.eq_nil_of_length_eq_zero hu]; exact hf v) rfl rfl
  rw [Matrix.smul_apply, tangleTensor_ofWord, tangleTensor_ofWord, hx, hx, hx,
    stateSum_eq_wordOp, stateSum_eq_wordOp]
  by_cases hxy : x 0 = y 0
  · have e : x = y := funext fun j => by rwa [Subsingleton.elim j 0]
    rw [← hxy, h (fun t => if t = [i] then 1 else 0) _ i (x 0) (by simp), e]
    simp
  · have e : x ≠ y := fun e => hxy (by rw [e])
    rw [h (fun _ => 0) _ (x 0) (x 0) (by simp [hxy]), wordOp_apply A hw _ rfl]
    simp [e]

end Straight

/-- Value. Over two indices, the box labelled by a matrix presents this matrix. -/
theorem tensorPlanarAlgebra_matrix (x : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℤ) :
    (tensorPlanarAlgebra ℤ (Fin 2)).toFun 1 (MonoidAlgebra.of ℤ _ (TangleB.box x)) = x :=
  tensorPlanarAlgebra_box ℤ (Fin 2) x

/-- Example. Let the tensor `x` have the entry `1` at two different indices and `0` at equal ones.
The partition function of the closed string with three boxes `x` is the number of colourings of the
three edges between the boxes, with three colours, such that the two edges at a box have different
colours. -/
theorem tensorPlanarAlgebra_triangle (x : Matrix (Fin 1 → Fin 3) (Fin 1 → Fin 3) ℤ)
    (hx : ∀ i j, x i j = if i 0 = j 0 then 0 else 1) :
    (tensorPlanarAlgebra ℤ (Fin 3)).partitionFunction false (MonoidAlgebra.of ℤ _
      (TangleB.closeRight (TangleB.box x * TangleB.box x * TangleB.box x))) = 6 := by
  rw [tensorPlanarAlgebra_partitionFunction ℤ (Fin 3) _ _ Fin.elim0, tangleTensor_closeRight]
  have h (T S : TangleB (Tensors ℤ (Fin 3)) false 1 1) : tangleTensor (fun _ x => x) (T * S) =
      tangleTensor (fun _ x => x) T * tangleTensor (fun _ x => x) S := by
    rw [← tensorHom_of, ← tensorHom_of, ← tensorHom_of, map_mul, map_mul]
  have hb := tangleTensor_box (L := Tensors ℤ (Fin 3)) (fun _ x => x) x
  have e : x = Matrix.of fun i j => if i 0 = j 0 then 0 else 1 := Matrix.ext hx
  rw [h, h, hb, e]
  decide

section Field

variable [Field K]

/-- Property. The planar algebra of tensors is a planar algebra in the strict sense, with
one-dimensional spaces of closed networks and closed loops that are not zero, if and only if the
dimension of the vector space is not zero in the field. -/
theorem tensorPlanarAlgebra_isPlanar_iff :
    (tensorPlanarAlgebra K I).IsPlanar ↔ (Fintype.card I : K) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hloop (s : Bool) (x : Fin 0 → I) : tangleTensor (fun _ x => x)
      (TangleB.closeRight (1 : TangleB (Tensors K I) s 1 1)) x x = Fintype.card I := by
    rw [tangleTensor_closeRight]
    refine (Finset.sum_congr rfl fun i _ => if_pos rfl).trans ?_
    simp
  have hstraight : (tensorPlanarAlgebra K I).straight 1 1 = ⊥ := by
    refine le_bot_iff.1 (Algebra.adjoin_le ?_)
    rintro _ ⟨w, hw, hp, rfl⟩
    rw [tensorPlanarAlgebra_of, tangleTensor_straight _ hw (hp 0 one_pos) i]
    exact Algebra.mem_bot.2 ⟨_, Algebra.algebraMap_eq_smul_one _⟩
  have h₀ : Module.finrank K (Tensors K I 0) = 1 := by simp [Module.finrank_matrix]
  have h₁ : tangleTensor (fun _ x => x)
      (TangleB.closeRight (1 : TangleB (Tensors K I) false 1 1)) = 0 ↔
        (Fintype.card I : K) = 0 := by
    rw [← Matrix.ext_iff]
    refine ⟨fun h => (hloop false Fin.elim0).symm.trans (h _ _), fun h x y => ?_⟩
    rw [Subsingleton.elim y x, hloop, h, Matrix.zero_apply]
  have h₂ : tangleTensor (fun _ x => x)
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB (Tensors K I) true 1 1))) = 0 ↔
        (Fintype.card I : K) = 0 := by
    rw [← Matrix.ext_iff]
    refine ⟨fun h => ?_, fun h x y => ?_⟩
    · have := h (fun _ => i) fun _ => i
      rwa [tangleTensor_addStrandLeft, if_pos rfl, hloop] at this
    · rw [tangleTensor_addStrandLeft, Subsingleton.elim (Fin.tail y) (Fin.tail x), hloop, h,
        ite_self, Matrix.zero_apply]
  rw [Presentation.IsPlanar, hstraight, Subalgebra.finrank_bot]
  rw [tensorPlanarAlgebra_of]
  refine ⟨fun h => mt h₁.2 h.2.2.1, fun h => ⟨h₀, rfl, mt h₁.1 h, ?_⟩⟩
  exact (tensorPlanarAlgebra_of K I _).trans_ne (mt h₂.1 h)

end Field

end TensorSanity

end Published.PlanarAlgebra
