import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple.Sanity
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.LinearAlgebra.TensorProduct.Tower


noncomputable section

open CategoryTheory TensorProduct QuiverHecke

namespace QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple

universe u

section Ind

variable {A B : Type u} [Ring A] [Ring B] (f : A →+* B)

def indRel (M : ModuleCat.{u} A) : Submodule B (B ⊗[ℤ] M) :=
  Submodule.span B {t | ∃ (b : B) (a : A) (m : M), t = (b * f a) ⊗ₜ m - b ⊗ₜ (a • m)}

abbrev IndObj (M : ModuleCat.{u} A) : Type u := (B ⊗[ℤ] M) ⧸ indRel f M

def indMk (M : ModuleCat.{u} A) (b : B) (m : M) : IndObj f M :=
  Submodule.Quotient.mk (b ⊗ₜ m)

theorem indMk_smul (M : ModuleCat.{u} A) (b b' : B) (m : M) :
    b' • indMk f M b m = indMk f M (b' * b) m := by
  simp [indMk, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']

theorem indMk_add (M : ModuleCat.{u} A) (b : B) (m m' : M) :
    indMk f M b (m + m') = indMk f M b m + indMk f M b m' := by
  simp only [indMk, TensorProduct.tmul_add, Submodule.Quotient.mk_add]

theorem indMk_balance (M : ModuleCat.{u} A) (b : B) (a : A) (m : M) :
    indMk f M (b * f a) m = indMk f M b (a • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, a, m, rfl⟩)

def indHomEquiv (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    (ModuleCat.of B (IndObj f M) ⟶ N) ≃ (M ⟶ (ModuleCat.restrictScalars f).obj N) where
  toFun φ := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj N)
    { toFun := fun m => φ.hom (indMk f M 1 m)
      map_add' := fun m m' => by
        simp only [indMk, TensorProduct.tmul_add, Submodule.Quotient.mk_add, map_add]
        rfl
      map_smul' := fun a m => by
        show φ.hom (indMk f M 1 (a • m)) = f a • φ.hom (indMk f M 1 m)
        rw [← map_smul, indMk_smul, mul_one, ← indMk_balance, one_mul] }
  invFun ψ := ModuleCat.ofHom ((indRel f M).liftQ (AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton B (M →ₗ[ℤ] N) ψ.hom.toAddMonoidHom.toIntLinearMap)) (by
      rw [indRel, Submodule.span_le]
      rintro _ ⟨b, a, m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, AlgebraTensorModule.lift_tmul,
        AlgebraTensorModule.lift_tmul]
      show (b * f a) • ψ.hom m - b • ψ.hom (a • m) = 0
      rw [map_smul, ModuleCat.restrictScalars.smul_def, mul_smul]
      exact sub_self _))
  left_inv φ := by
    ext : 1
    apply Submodule.linearMap_qext
    apply AlgebraTensorModule.ext
    intro b m
    show b • φ.hom (indMk f M 1 m) = φ.hom (indMk f M b m)
    rw [← map_smul, indMk_smul, mul_one]
  right_inv ψ := by
    ext m
    show (1 : B) • ψ.hom m = ψ.hom m
    rw [one_smul]

def ind : ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  Adjunction.leftAdjointOfEquiv (G := ModuleCat.restrictScalars f)
    (F_obj := fun M => ModuleCat.of B (IndObj f M)) (indHomEquiv f) fun _ _ _ _ _ => rfl

def indAdj : ind f ⊣ ModuleCat.restrictScalars f :=
  Adjunction.adjunctionOfEquivLeft _ _

theorem indHomEquiv_symm_indMk {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (b : B) (m : M) :
    ((indHomEquiv f M N).symm ψ).hom (indMk f M b m) = b • ψ.hom m := rfl

theorem ind_map_indMk {M M' : ModuleCat.{u} A} (g : M ⟶ M') (b : B) (m : M) :
    ((ind f).map g).hom (indMk f M b m) = indMk f M' b (g.hom m) := by
  show b • indMk f M' 1 (g.hom m) = _
  rw [indMk_smul, mul_one]

theorem ind_hom_ext {M : ModuleCat.{u} A} {N : ModuleCat.{u} B} {φ ψ : (ind f).obj M ⟶ N}
    (h : ∀ m, φ.hom (indMk f M 1 m) = ψ.hom (indMk f M 1 m)) : φ = ψ :=
  (indHomEquiv f M N).injective (by ext m; exact h m)

def indRightMulAux (c : B) (hc : ∀ a, f a * c = c * f a) (M : ModuleCat.{u} A) :
    M ⟶ (ModuleCat.restrictScalars f).obj ((ind f).obj M) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj ((ind f).obj M))
    { toFun := fun m => indMk f M c m
      map_add' := fun m m' => by
        simp only [indMk, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun a m => by
        show indMk f M c (a • m) = f a • indMk f M c m
        rw [← indMk_balance, indMk_smul, hc] }

def indRightMul (c : B) (hc : ∀ a, f a * c = c * f a) : ind f ⟶ ind f where
  app M := (indHomEquiv f M _).symm (indRightMulAux f c hc M)
  naturality M M' g := ind_hom_ext f fun m => by
    show ((indHomEquiv f M' _).symm (indRightMulAux f c hc M')).hom
        (((ind f).map g).hom (indMk f M 1 m)) =
      ((ind f).map g).hom (((indHomEquiv f M _).symm (indRightMulAux f c hc M)).hom
        (indMk f M 1 m))
    rw [ind_map_indMk, indHomEquiv_symm_indMk, indHomEquiv_symm_indMk, one_smul, one_smul]
    exact (ind_map_indMk f g c m).symm

theorem indRightMul_indMk (c : B) (hc : ∀ a, f a * c = c * f a) (M : ModuleCat.{u} A) (b : B)
    (m : M) : ((indRightMul f c hc).app M).hom (indMk f M b m) = indMk f M (b * c) m := by
  show b • indMk f M c m = _
  rw [indMk_smul]

section Two

variable {C' : Type u} [Ring C'] (g : B →+* C')

def ind2RightMulAux (c : C') (hc : ∀ a, g (f a) * c = c * g (f a)) (M : ModuleCat.{u} A) :
    M ⟶ (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj ((ind g).obj ((ind f).obj M))) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj ((ind g).obj ((ind f).obj M))))
    { toFun := fun m => indMk g ((ind f).obj M) c (indMk f M 1 m)
      map_add' := fun m m' => by
        show indMk g ((ind f).obj M) c (indMk f M 1 (m + m')) =
          indMk g ((ind f).obj M) c (indMk f M 1 m) + indMk g ((ind f).obj M) c (indMk f M 1 m')
        rw [indMk_add]
        exact indMk_add g ((ind f).obj M) c _ _
      map_smul' := fun a m => by
        have h1 : indMk f M 1 (a • m) = f a • indMk f M 1 m := by
          rw [← indMk_balance, indMk_smul, one_mul, mul_one]
        show indMk g ((ind f).obj M) c (indMk f M 1 (a • m)) =
          g (f a) • indMk g ((ind f).obj M) c (indMk f M 1 m)
        calc indMk g ((ind f).obj M) c (indMk f M 1 (a • m))
            = indMk g ((ind f).obj M) c (f a • (indMk f M 1 m : (ind f).obj M)) :=
              congrArg _ h1
          _ = indMk g ((ind f).obj M) (c * g (f a)) (indMk f M 1 m) :=
              (indMk_balance g ((ind f).obj M) c (f a) _).symm
          _ = g (f a) • indMk g ((ind f).obj M) c (indMk f M 1 m) := by
              rw [← hc]; exact (indMk_smul g _ c _ _).symm }

theorem ind2_hom_ext {M : ModuleCat.{u} A} {N : ModuleCat.{u} C'}
    {φ ψ : (ind g).obj ((ind f).obj M) ⟶ N}
    (h : ∀ m, φ.hom (indMk g _ 1 (indMk f M 1 m)) = ψ.hom (indMk g _ 1 (indMk f M 1 m))) :
    φ = ψ :=
  (indHomEquiv g _ N).injective ((indHomEquiv f M _).injective (by ext m; exact h m))

def ind2RightMulApp (c : C') (hc : ∀ a, g (f a) * c = c * g (f a)) (M : ModuleCat.{u} A) :
    (ind g).obj ((ind f).obj M) ⟶ (ind g).obj ((ind f).obj M) :=
  (indHomEquiv g _ _).symm ((indHomEquiv f M _).symm (ind2RightMulAux f g c hc M))

theorem ind2RightMulApp_spec (c : C') (hc : ∀ a, g (f a) * c = c * g (f a))
    (M : ModuleCat.{u} A) (m : M) :
    (ind2RightMulApp f g c hc M).hom (indMk g ((ind f).obj M) 1 (indMk f M 1 m)) =
      indMk g ((ind f).obj M) c (indMk f M 1 m) := by
  change (1 : C') • ((g 1) • (indMk g ((ind f).obj M) c (indMk f M 1 m) : IndObj g _)) = _
  rw [map_one, one_smul, one_smul]

def ind2RightMul (c : C') (hc : ∀ a, g (f a) * c = c * g (f a)) :
    ind f ⋙ ind g ⟶ ind f ⋙ ind g where
  app M := ind2RightMulApp f g c hc M
  naturality M M' h := ind2_hom_ext f g fun m => by
    change (ind2RightMulApp f g c hc M').hom (((ind g).map ((ind f).map h)).hom
        (indMk g ((ind f).obj M) 1 (indMk f M 1 m))) = ((ind g).map ((ind f).map h)).hom
        ((ind2RightMulApp f g c hc M).hom (indMk g ((ind f).obj M) 1 (indMk f M 1 m)))
    refine (congrArg (ind2RightMulApp f g c hc M').hom
      ((ind_map_indMk g ((ind f).map h) 1 _).trans (congrArg _ (ind_map_indMk f h 1 m)))).trans ?_
    refine (ind2RightMulApp_spec f g c hc M' (h.hom m)).trans ?_
    refine Eq.trans ?_ (congrArg ((ind g).map ((ind f).map h)).hom
      (ind2RightMulApp_spec f g c hc M m).symm)
    exact ((congrArg _ (ind_map_indMk f h 1 m)).symm.trans
      (ind_map_indMk g ((ind f).map h) c _).symm)

end Two

end Ind

section NilHecke

variable (k : Type u) [CommRing k] (n : ℕ)

abbrev dot (a : Fin n) : NilAffineHecke k n := Hull.gen _ n _ (.dot a fun _ => ())

theorem hull_rel {x y : FreeAlgebra k (Gen Unit n)}
    (h : Rel (0 : Matrix Unit Unit (MvPolynomial (Fin 2) k)) x y) :
    (RingQuot.mkAlgHom k _ x : NilAffineHecke k n) = RingQuot.mkAlgHom k _ y :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

theorem dot_commute (a b : Fin n) : Commute (dot k n a) (dot k n b) := by
  have := hull_rel k n (Rel.dot_comm a b fun _ => ())
  simpa [Commute, SemiconjBy, dot, Hull.gen] using this

theorem T_dot_commute (j : ℕ) (hj : j < n - 1) (a : Fin n) (h₁ : a.1 ≠ j) (h₂ : a.1 ≠ j + 1) :
    Commute (NilAffineHecke.T k n j) (dot k n a) := by
  have := hull_rel k n (Rel.mixed ⟨j, hj⟩ a fun _ => ())
  have hs : sw ⟨j, hj⟩ a = a := Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (congrArg Fin.val h))
    (fun h => h₂ (congrArg Fin.val h))
  have hl : a ≠ lft ⟨j, hj⟩ := fun h => h₁ (congrArg Fin.val h)
  have hr : a ≠ rgt ⟨j, hj⟩ := fun h => h₂ (congrArg Fin.val h)
  rw [hs] at this
  simp only [hl, hr, if_false, ite_self, map_sub, map_mul, map_zero] at this
  rw [NilAffineHecke.T, dif_pos hj]
  exact sub_eq_zero.1 this

theorem commute_poly (z : NilAffineHecke k n) (g : MvPolynomial (Fin n) k)
    (h : ∀ s ∈ g.support, ∀ a, s a ≠ 0 → Commute z (dot k n a)) :
    Commute z (NilAffineHecke.poly k n g) := by
  refine Commute.sum_right _ _ _ fun s hs => ((Commute.list_prod_right _ _ fun y hy => ?_).mul_right
    (Commute.one_right z)).smul_right _
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
  by_cases ha : s a = 0
  · rw [ha, pow_zero]; exact Commute.one_right z
  · exact (h s hs a ha).pow_right _

abbrev cross (i : Fin (n - 1)) : NilAffineHecke k n := Hull.gen _ n _ (.cross i fun _ => ())

theorem idem_eq_one : (Hull.gen _ n _ (.idem fun _ => ()) : NilAffineHecke k n) = 1 := by
  have : (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.idem fun _ : Fin n => ()) - 1) :
      NilAffineHecke k n) = RingQuot.mkAlgHom k _ 0 := RingQuot.mkAlgHom_rel k (Or.inr ⟨rfl, rfl⟩)
  rw [map_sub, map_one, map_zero, sub_eq_zero] at this
  exact this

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
    NilAffineHecke.poly k n g = (ev k n g : NilAffineHecke k n) := by
  change _ = (Dots k n).val (ev k n g)
  rw [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, NilAffineHecke.poly, evalMul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, AlgHom.commutes, ← List.prod_ofFn, map_list_prod, List.map_ofFn, mul_one,
    Algebra.smul_def]
  rfl

theorem cross_commute_poly [IsDomain k] (i : Fin (n - 1)) (g : MvPolynomial (Fin n) k)
    (hg : MvPolynomial.rename (sw i) g = g) :
    Commute (cross k n i) (NilAffineHecke.poly k n g) := by
  obtain ⟨q, h1, h2⟩ := demazure k n i g
  rw [hg, sub_self] at h2
  have hq : q = 0 := (mul_eq_zero.1 h2).resolve_left
    (sub_ne_zero.2 fun h => lft_ne_rgt n i (MvPolynomial.X_injective h))
  rw [hq, map_zero, ZeroMemClass.coe_zero, add_zero, hg] at h1
  rw [poly_eq_ev]
  exact h1

theorem T_commute [IsDomain k] (i : ℕ) {z : NilAffineHecke k n}
    (hz : z ∈ NilAffineHecke.parabolic k n i) : Commute z (NilAffineHecke.T k n i) := by
  by_cases hin : i < n - 1
  swap
  · rw [NilAffineHecke.T, dif_neg hin]; exact Commute.one_right z
  have key : NilAffineHecke.parabolic k n i ≤
      Subalgebra.centralizer k {NilAffineHecke.T k n i} := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨j, hj, rfl⟩ | ⟨g, hg, rfl⟩) <;>
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · have hj : j < i - 1 := hj
      rw [NilAffineHecke.T, NilAffineHecke.T, dif_pos hin, dif_pos (show j < n - 1 by omega)]
      simpa [Hull.gen] using hull_rel k n (Rel.far ⟨i, hin⟩ ⟨j, by omega⟩ (fun _ => ())
        (Or.inr (show j + 1 < i by omega)))
    · rw [NilAffineHecke.T, dif_pos hin]
      refine (cross_commute_poly k n ⟨i, hin⟩ g (hg _ fun a ha => ?_)).eq
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_) <;>
        · have := congrArg Fin.val h; simp [lft, rgt] at this; omega
  exact ((Subalgebra.mem_centralizer_iff k).1 (key hz) _ rfl).symm

theorem parabolic_mono (i : ℕ) :
    NilAffineHecke.parabolic k n i ≤ NilAffineHecke.parabolic k n (i + 1) :=
  Algebra.adjoin_mono (Set.union_subset_union
    (Set.image_mono fun j (hj : j < i - 1) => show j < i + 1 - 1 by omega)
    (Set.image_mono fun _ (hf : ∀ σ : Equiv.Perm (Fin n), (∀ a : Fin n, a.1 < i → σ a = a) →
      MvPolynomial.rename σ _ = _) σ hσ => hf σ fun a ha => hσ a (by omega)))

abbrev Par (i : ℕ) : Type u := NilAffineHecke.parabolic k n i

instance (i : ℕ) : Ring (Par k n i) := inferInstanceAs (Ring (NilAffineHecke.parabolic k n i))

def incl (i : ℕ) : Par k n i →+* Par k n (i + 1) :=
  (Subalgebra.inclusion (parabolic_mono k n i)).toRingHom

theorem poly_X_mem (i : ℕ) (h : i < n) :
    NilAffineHecke.poly k n (MvPolynomial.X ⟨i, h⟩) ∈ NilAffineHecke.parabolic k n (i + 1) :=
  Algebra.subset_adjoin (Or.inr ⟨MvPolynomial.X ⟨i, h⟩, fun σ hσ => by
    rw [MvPolynomial.rename_X, hσ _ (show i < i + 1 by omega)], rfl⟩)

theorem poly_X_commute (i : ℕ) (h : i < n) {z : NilAffineHecke k n}
    (hz : z ∈ NilAffineHecke.parabolic k n i) :
    Commute z (NilAffineHecke.poly k n (MvPolynomial.X ⟨i, h⟩)) := by
  have key : NilAffineHecke.parabolic k n i ≤
      Subalgebra.centralizer k {NilAffineHecke.poly k n (MvPolynomial.X ⟨i, h⟩)} := by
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
      · rw [NilAffineHecke.T, dif_neg hjn]; exact Commute.one_left _
    · exact (commute_poly k n _ g fun _ _ a _ =>
        (commute_poly k n _ _ fun _ _ b _ => dot_commute k n a b).symm).eq
  exact ((Subalgebra.mem_centralizer_iff k).1 (key hz) _ rfl).symm

def xElt (i : ℕ) : NilAffineHecke.parabolic k n (i + 1) :=
  if h : i < n then ⟨_, poly_X_mem k n i h⟩ else 0

theorem xElt_comm (i : ℕ) (a : NilAffineHecke.parabolic k n i) :
    incl k n i a * xElt k n i = xElt k n i * incl k n i a := by
  unfold xElt
  split_ifs with h
  · exact Subtype.ext (poly_X_commute k n i h a.2).eq
  · rw [mul_zero, zero_mul]

def xNat (i : ℕ) : ind (incl k n i) ⟶ ind (incl k n i) :=
  indRightMul (incl k n i) (xElt k n i) (xElt_comm k n i)

def tauElt (i : ℕ) : Par k n (i + 1 + 1) :=
  ⟨NilAffineHecke.T k n i, Algebra.subset_adjoin (Or.inl ⟨i, show i < i + 1 + 1 - 1 by omega, rfl⟩)⟩

theorem tauElt_comm [IsDomain k] (i : ℕ) (a : Par k n i) :
    incl k n (i + 1) (incl k n i a) * tauElt k n i =
      tauElt k n i * incl k n (i + 1) (incl k n i a) :=
  Subtype.ext (T_commute k n i a.2).eq

def tauNat [IsDomain k] (i : ℕ) :
    ind (incl k n i) ⋙ ind (incl k n (i + 1)) ⟶ ind (incl k n i) ⋙ ind (incl k n (i + 1)) :=
  ind2RightMul (incl k n i) (incl k n (i + 1)) (tauElt k n i) (tauElt_comm k n i)

theorem parabolicRes_eq (i : ℕ) :
    TwoKacMoody.parabolicRes.{u} k n i = ModuleCat.restrictScalars (incl k n i) := by
  unfold TwoKacMoody.parabolicRes incl
  rfl

end NilHecke

def tildeAction (k : Type u) [CommRing k] [IsDomain k] (n : ℕ) : TwoKacMoody.TildeAction k n where
  ind i := ind (incl k n i)
  adj i := by rw [parabolicRes_eq]; exact indAdj (incl k n i)
  x i := xNat k n i
  tau i := tauNat k n i

def tildeL2 : TwoKacMoody.TildeAction ℚ 2 := tildeAction ℚ 2

end QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple
