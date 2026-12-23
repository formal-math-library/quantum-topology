import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke


noncomputable section

namespace QuiverHecke.NilAffineHecke

universe u

variable (k : Type u) [CommRing k] (n : ℕ)

theorem parabolic_le {i j : ℕ} (h : i ≤ j) : parabolic k n i ≤ parabolic k n j :=
  Algebra.adjoin_mono (Set.union_subset_union
    (Set.image_mono fun a (ha : a < i - 1) => show a < j - 1 by omega)
    (Set.image_mono fun _ (hf : ∀ σ : Equiv.Perm (Fin n), (∀ a : Fin n, a.1 < i → σ a = a) →
      MvPolynomial.rename σ _ = _) σ hσ => hf σ fun a ha => hσ a (by omega)))

theorem parabolic_mono (i : ℕ) : parabolic k n i ≤ parabolic k n (i + 1) :=
  parabolic_le k n (Nat.le_succ i)

abbrev dot (a : Fin n) : NilAffineHecke k n := Hull.gen _ n _ (.dot a fun _ => ())

abbrev cross (i : Fin (n - 1)) : NilAffineHecke k n := Hull.gen _ n _ (.cross i fun _ => ())

theorem hull_rel {x y : FreeAlgebra k (Gen Unit n)}
    (h : Rel (0 : Matrix Unit Unit (MvPolynomial (Fin 2) k)) x y) :
    (RingQuot.mkAlgHom k _ x : NilAffineHecke k n) = RingQuot.mkAlgHom k _ y :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

theorem idem_eq_one : (Hull.gen _ n _ (.idem fun _ => ()) : NilAffineHecke k n) = 1 := by
  have : (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.idem fun _ : Fin n => ()) - 1) :
      NilAffineHecke k n) = RingQuot.mkAlgHom k _ 0 := RingQuot.mkAlgHom_rel k (Or.inr ⟨rfl, rfl⟩)
  rw [map_sub, map_one, map_zero, sub_eq_zero] at this
  exact this

theorem dot_commute (a b : Fin n) : Commute (dot k n a) (dot k n b) := by
  have := hull_rel k n (Rel.dot_comm a b fun _ => ())
  simpa [Commute, SemiconjBy, dot, Hull.gen] using this

theorem T_dot_commute (j : ℕ) (hj : j < n - 1) (a : Fin n) (h₁ : a.1 ≠ j) (h₂ : a.1 ≠ j + 1) :
    Commute (T k n j) (dot k n a) := by
  have := hull_rel k n (Rel.mixed ⟨j, hj⟩ a fun _ => ())
  have hs : sw ⟨j, hj⟩ a = a := Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (congrArg Fin.val h))
    (fun h => h₂ (congrArg Fin.val h))
  have hl : a ≠ lft ⟨j, hj⟩ := fun h => h₁ (congrArg Fin.val h)
  have hr : a ≠ rgt ⟨j, hj⟩ := fun h => h₂ (congrArg Fin.val h)
  rw [hs] at this
  simp only [hl, hr, if_false, ite_self, map_sub, map_mul, map_zero] at this
  rw [T, dif_pos hj]
  exact sub_eq_zero.1 this

theorem commute_poly (z : NilAffineHecke k n) (g : MvPolynomial (Fin n) k)
    (h : ∀ s ∈ g.support, ∀ a, s a ≠ 0 → Commute z (dot k n a)) :
    Commute z (poly k n g) := by
  refine Commute.sum_right _ _ _ fun s hs => ((Commute.list_prod_right _ _ fun y hy => ?_).mul_right
    (Commute.one_right z)).smul_right _
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
  by_cases ha : s a = 0
  · rw [ha, pow_zero]; exact Commute.one_right z
  · exact (h s hs a ha).pow_right _

theorem cross_dot (i : Fin (n - 1)) (a : Fin n) :
    cross k n i * dot k n a - dot k n (sw i a) * cross k n i =
      if a = lft i then -1 else if a = rgt i then 1 else 0 := by
  have := hull_rel k n (Rel.mixed i a fun _ => ())
  simp only [if_true, map_sub, map_mul] at this
  refine this.trans ?_
  split_ifs <;> simp [← idem_eq_one k n, Hull.gen]

theorem cross_dot_lft (i : Fin (n - 1)) :
    cross k n i * dot k n (lft i) = dot k n (rgt i) * cross k n i - 1 := by
  have := cross_dot k n i (lft i)
  rw [sw, Equiv.swap_apply_left, if_pos rfl] at this
  rw [← sub_add_cancel (cross k n i * dot k n (lft i)) (dot k n (rgt i) * cross k n i), this]
  abel

theorem lft_ne_rgt (i : Fin (n - 1)) : rgt i ≠ lft i := fun h => by
  have := congrArg Fin.val h
  simp [lft, rgt] at this

theorem cross_dot_rgt (i : Fin (n - 1)) :
    cross k n i * dot k n (rgt i) = dot k n (lft i) * cross k n i + 1 := by
  have := cross_dot k n i (rgt i)
  rw [sw, Equiv.swap_apply_right, if_neg (lft_ne_rgt n i), if_pos rfl] at this
  rw [← sub_add_cancel (cross k n i * dot k n (rgt i)) (dot k n (lft i) * cross k n i), this]
  abel

theorem cross_dot_other (i : Fin (n - 1)) (a : Fin n) (h₁ : a ≠ lft i) (h₂ : a ≠ rgt i) :
    cross k n i * dot k n a = dot k n a * cross k n i := by
  have := cross_dot k n i a
  rw [sw, Equiv.swap_apply_of_ne_of_ne h₁ h₂, if_neg h₁, if_neg h₂] at this
  exact sub_eq_zero.1 this

abbrev Dots : Subalgebra k (NilAffineHecke k n) := Algebra.adjoin k (Set.range (dot k n))

theorem dots_isMulCommutative : IsMulCommutative (Dots k n) :=
  Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact (dot_commute k n a b).eq)

instance : CommRing (Dots k n) :=
  { (inferInstance : Ring (Dots k n)) with
    mul_comm := (dots_isMulCommutative k n).is_comm.comm }

def ev : MvPolynomial (Fin n) k →ₐ[k] Dots k n :=
  MvPolynomial.aeval fun a => ⟨dot k n a, Algebra.subset_adjoin ⟨a, rfl⟩⟩

theorem ev_X (a : Fin n) : (ev k n (MvPolynomial.X a) : NilAffineHecke k n) = dot k n a := by
  simp [ev]

theorem ev_C (r : k) :
    (ev k n (MvPolynomial.C r) : NilAffineHecke k n) = algebraMap k (NilAffineHecke k n) r := by
  simp [ev]

theorem ev_mul (p q : MvPolynomial (Fin n) k) :
    (ev k n (p * q) : NilAffineHecke k n) = ev k n p * ev k n q := by
  rw [map_mul]; rfl

theorem ev_sub (p q : MvPolynomial (Fin n) k) :
    (ev k n (p - q) : NilAffineHecke k n) = ev k n p - ev k n q := by
  rw [map_sub]; rfl

theorem ev_add (p q : MvPolynomial (Fin n) k) :
    (ev k n (p + q) : NilAffineHecke k n) = ev k n p + ev k n q := by
  rw [map_add]; rfl

theorem demazure (i : Fin (n - 1)) (p : MvPolynomial (Fin n) k) :
    ∃ q, cross k n i * ev k n p = ev k n (MvPolynomial.rename (sw i) p) * cross k n i + ev k n q ∧
      (MvPolynomial.X (rgt i) - MvPolynomial.X (lft i)) * q = p - MvPolynomial.rename (sw i) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, ?_, ?_⟩
    · rw [MvPolynomial.rename_C, ev_C, map_zero, ZeroMemClass.coe_zero, add_zero]
      exact (Algebra.commutes r _).symm
    · rw [MvPolynomial.rename_C, mul_zero, sub_self]
  | add p q hp hq =>
    obtain ⟨p', hp1, hp2⟩ := hp
    obtain ⟨q', hq1, hq2⟩ := hq
    refine ⟨p' + q', ?_, ?_⟩
    · rw [ev_add, mul_add, hp1, hq1, map_add, ev_add, ev_add, add_mul]; abel
    · rw [mul_add, hp2, hq2, map_add]; abel
  | mul_X p a hp =>
    obtain ⟨q, h1, h2⟩ := hp
    rw [map_mul (MvPolynomial.rename _), MvPolynomial.rename_X, ev_mul, ev_mul, ev_X, ev_X,
      ← mul_assoc, h1, add_mul, mul_assoc]
    by_cases hl : a = lft i
    · subst hl
      refine ⟨q * MvPolynomial.X (lft i) - MvPolynomial.rename (sw i) p, ?_, ?_⟩
      · rw [cross_dot_lft, sw, Equiv.swap_apply_left, ← sw]
        simp only [ev_mul, ev_sub, ev_X, mul_sub, mul_one, mul_assoc]
        abel
      · rw [sw, Equiv.swap_apply_left, ← sw]
        linear_combination MvPolynomial.X (lft i) * h2
    by_cases hr : a = rgt i
    · subst hr
      refine ⟨q * MvPolynomial.X (rgt i) + MvPolynomial.rename (sw i) p, ?_, ?_⟩
      · rw [cross_dot_rgt, sw, Equiv.swap_apply_right, ← sw]
        simp only [ev_mul, ev_add, ev_X, mul_add, mul_one, mul_assoc]
        abel
      · rw [sw, Equiv.swap_apply_right, ← sw]
        linear_combination MvPolynomial.X (rgt i) * h2
    · refine ⟨q * MvPolynomial.X a, ?_, ?_⟩
      · rw [cross_dot_other k n i a hl hr, sw, Equiv.swap_apply_of_ne_of_ne hl hr, ← sw]
        simp only [ev_mul, ev_X, mul_assoc]
      · rw [sw, Equiv.swap_apply_of_ne_of_ne hl hr, ← sw]
        linear_combination MvPolynomial.X a * h2

theorem poly_eq_ev (g : MvPolynomial (Fin n) k) :
    poly k n g = (ev k n g : NilAffineHecke k n) := by
  change _ = (Dots k n).val (ev k n g)
  rw [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, poly, evalMul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, AlgHom.commutes, ← List.prod_ofFn, map_list_prod, List.map_ofFn, mul_one,
    Algebra.smul_def]
  rfl

theorem cross_commute_poly [IsDomain k] (i : Fin (n - 1)) (g : MvPolynomial (Fin n) k)
    (hg : MvPolynomial.rename (sw i) g = g) :
    Commute (cross k n i) (poly k n g) := by
  obtain ⟨q, h1, h2⟩ := demazure k n i g
  rw [hg, sub_self] at h2
  have hq : q = 0 := (mul_eq_zero.1 h2).resolve_left
    (sub_ne_zero.2 fun h => lft_ne_rgt n i (MvPolynomial.X_injective h))
  rw [hq, map_zero, ZeroMemClass.coe_zero, add_zero, hg] at h1
  rw [poly_eq_ev]
  exact h1

theorem T_commute [IsDomain k] (i : ℕ) {z : NilAffineHecke k n}
    (hz : z ∈ parabolic k n i) : Commute z (T k n i) := by
  by_cases hin : i < n - 1
  swap
  · rw [T, dif_neg hin]; exact Commute.one_right z
  have key : parabolic k n i ≤ Subalgebra.centralizer k {T k n i} := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨j, hj, rfl⟩ | ⟨g, hg, rfl⟩) <;>
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · have hj : j < i - 1 := hj
      rw [T, T, dif_pos hin, dif_pos (show j < n - 1 by omega)]
      simpa [Hull.gen] using hull_rel k n (Rel.far ⟨i, hin⟩ ⟨j, by omega⟩ (fun _ => ())
        (Or.inr (show j + 1 < i by omega)))
    · rw [T, dif_pos hin]
      refine (cross_commute_poly k n ⟨i, hin⟩ g (hg _ fun a ha => ?_)).eq
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_) <;>
        · have := congrArg Fin.val h; simp [lft, rgt] at this; omega
  exact ((Subalgebra.mem_centralizer_iff k).1 (key hz) _ rfl).symm

theorem poly_X_commute (i : ℕ) (h : i < n) {z : NilAffineHecke k n}
    (hz : z ∈ parabolic k n i) :
    Commute z (poly k n (MvPolynomial.X ⟨i, h⟩)) := by
  have key : parabolic k n i ≤
      Subalgebra.centralizer k {poly k n (MvPolynomial.X ⟨i, h⟩)} := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨j, hj, rfl⟩ | ⟨g, -, rfl⟩) <;>
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · refine (commute_poly k n _ _ fun s hs a ha => ?_).symm.eq
      have hj : j < i - 1 := hj
      by_cases hjn : j < n - 1
      · have hs := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hs)
        subst hs
        have : a = ⟨i, h⟩ := by
          by_contra hne
          rw [Finsupp.single_apply, if_neg fun e => hne e.symm] at ha
          exact ha rfl
        subst this
        exact T_dot_commute k n j hjn _ (by simp only; omega) (by simp only; omega)
      · rw [T, dif_neg hjn]; exact Commute.one_left _
    · exact (commute_poly k n _ g fun _ _ a _ =>
        (commute_poly k n _ _ fun _ _ b _ => dot_commute k n a b).symm).eq
  exact ((Subalgebra.mem_centralizer_iff k).1 (key hz) _ rfl).symm

end QuiverHecke.NilAffineHecke
