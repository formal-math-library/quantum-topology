import Canon.RepresentationTheory.Categorification.KLR.ParabolicInclusion.Strands


noncomputable section

open QuiverHecke

namespace QuiverHecke

variable {k : Type*} [CommRing k] {I : Type*} {m m' n : ℕ} (hd : m + m' = n)
  {Q : Matrix I I (MvPolynomial (Fin 2) k)}

theorem labels_sideLeft (j : Fin m' → I) (g : Gen I m) :
    (g.sideLeft hd j).labels = juxt hd g.labels j := by
  cases g <;> rfl

theorem labels_sideRight (i : Fin m → I) (g : Gen I m') :
    (g.sideRight hd i).labels = juxt hd i g.labels := by
  cases g <;> rfl

theorem topLabels_sideLeft (j : Fin m' → I) (g : Gen I m) :
    (g.sideLeft hd j).topLabels = juxt hd g.topLabels j := by
  cases g with
  | idem i => rfl
  | dot a i => rfl
  | cross c i => exact (juxt_comp_sw_left hd i j c).symm

theorem topLabels_sideRight (i : Fin m → I) (g : Gen I m') :
    (g.sideRight hd i).topLabels = juxt hd i g.topLabels := by
  cases g with
  | idem j => rfl
  | dot b j => rfl
  | cross c j => exact (juxt_comp_sw_right hd i j c).symm

theorem Hull.gen_mul_gen_of_ne (X Y : Gen I n) (hne : X.labels ≠ Y.topLabels) :
    Hull.gen Q n ∅ X * Hull.gen Q n ∅ Y = 0 := by
  classical
  rw [← Hull.gen_mul_gen_idem_labels X, ← Hull.gen_idem_topLabels_mul_gen Y, mul_assoc,
    ← mul_assoc (Hull.gen Q n ∅ (.idem X.labels)), Hull.gen_idem_mul_gen_idem, if_neg hne,
    zero_mul, mul_zero]

theorem Hull.mk_rel {x y : FreeAlgebra k (Gen I n)} (r : Rel Q x y) :
    RingQuot.mkAlgHom k (fun a b => Rel Q a b ∨ a ∈ (∅ : Set (FreeAlgebra k (Gen I n))) ∧ b = 0) x =
      RingQuot.mkAlgHom k _ y :=
  RingQuot.mkAlgHom_rel k (Or.inl r)

theorem juxt_comm_idem_left (i : Fin m → I) (g' : Gen I m') :
    Hull.gen Q n ∅ ((Gen.idem i).sideLeft hd g'.topLabels) *
        Hull.gen Q n ∅ (g'.sideRight hd i) =
      Hull.gen Q n ∅ (g'.sideRight hd i) * Hull.gen Q n ∅ ((Gen.idem i).sideLeft hd g'.labels) := by
  change Hull.gen Q n ∅ (.idem (juxt hd i g'.topLabels)) * _ =
    _ * Hull.gen Q n ∅ (.idem (juxt hd i g'.labels))
  rw [← topLabels_sideRight, ← labels_sideRight, Hull.gen_idem_topLabels_mul_gen,
    Hull.gen_mul_gen_idem_labels]

theorem juxt_comm_idem_right (g : Gen I m) (j : Fin m' → I) :
    Hull.gen Q n ∅ (g.sideLeft hd j) * Hull.gen Q n ∅ ((Gen.idem j).sideRight hd g.labels) =
      Hull.gen Q n ∅ ((Gen.idem j).sideRight hd g.topLabels) *
        Hull.gen Q n ∅ (g.sideLeft hd j) := by
  change _ * Hull.gen Q n ∅ (.idem (juxt hd g.labels j)) =
    Hull.gen Q n ∅ (.idem (juxt hd g.topLabels j)) * _
  rw [← topLabels_sideLeft, ← labels_sideLeft, Hull.gen_idem_topLabels_mul_gen,
    Hull.gen_mul_gen_idem_labels]

theorem juxt_comm (g : Gen I m) (g' : Gen I m') :
    Hull.gen Q n ∅ (g.sideLeft hd g'.topLabels) * Hull.gen Q n ∅ (g'.sideRight hd g.labels) =
      Hull.gen Q n ∅ (g'.sideRight hd g.topLabels) * Hull.gen Q n ∅ (g.sideLeft hd g'.labels) := by
  cases g' with
  | idem j => exact juxt_comm_idem_right hd g j
  | dot b j =>
    cases g with
    | idem i => exact juxt_comm_idem_left hd i _
    | dot a i =>
      have r := Hull.mk_rel (Q := Q) (Rel.dot_comm (leftPos hd a) (rightPos hd b) (juxt hd i j))
      rw [map_mul, map_mul] at r
      exact r
    | cross c i =>
      have hb := b.isLt
      have hc := c.isLt
      have h1 : rightPos hd b ≠ lft (leftCr hd c) := fun e =>
        absurd (congrArg Fin.val e) (show m + b.1 ≠ c.1 by omega)
      have h2 : rightPos hd b ≠ rgt (leftCr hd c) := fun e =>
        absurd (congrArg Fin.val e) (show m + b.1 ≠ c.1 + 1 by omega)
      have r := Hull.mk_rel (Q := Q) (Rel.mixed (leftCr hd c) (rightPos hd b) (juxt hd i j))
      rw [if_neg h1, if_neg h2, ite_self, map_zero, map_sub, sub_eq_zero, map_mul, map_mul,
        show sw (leftCr hd c) (rightPos hd b) = rightPos hd b from
          Equiv.swap_apply_of_ne_of_ne h1 h2, ← juxt_comp_sw_left] at r
      exact r
  | cross d j =>
    cases g with
    | idem i => exact juxt_comm_idem_left hd i _
    | dot a i =>
      have ha := a.isLt
      have h1 : leftPos hd a ≠ lft (rightCr hd d) := fun e =>
        absurd (congrArg Fin.val e) (show a.1 ≠ m + d.1 by omega)
      have h2 : leftPos hd a ≠ rgt (rightCr hd d) := fun e =>
        absurd (congrArg Fin.val e) (show a.1 ≠ m + d.1 + 1 by omega)
      have r := Hull.mk_rel (Q := Q) (Rel.mixed (rightCr hd d) (leftPos hd a) (juxt hd i j))
      rw [if_neg h1, if_neg h2, ite_self, map_zero, map_sub, sub_eq_zero, map_mul, map_mul,
        show sw (rightCr hd d) (leftPos hd a) = leftPos hd a from
          Equiv.swap_apply_of_ne_of_ne h1 h2, ← juxt_comp_sw_right] at r
      exact r.symm
    | cross c i =>
      have hc := c.isLt
      have r := Hull.mk_rel (Q := Q) (Rel.far (leftCr hd c) (rightCr hd d) (juxt hd i j)
        (Or.inl (show c.1 + 1 < m + d.1 by omega)))
      rw [map_mul, map_mul, ← juxt_comp_sw_left, ← juxt_comp_sw_right] at r
      exact r

end QuiverHecke
