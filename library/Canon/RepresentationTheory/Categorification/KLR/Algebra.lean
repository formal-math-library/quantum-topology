import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum
import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke

noncomputable section

open CategoryTheory MvPolynomial FreeAlgebra QuiverHecke

namespace KLR

variable {I : Type*} {m : ℕ}

def Generator.IsBraidLike : Generator I → Prop
  | .dot _ | .crossing _ _ => True
  | .cup _ _ | .cap _ _ => False

inductive IsBraidLike : {w w' : Word I} → (DiagramCategory.mk w ⟶ DiagramCategory.mk w') → Prop
  | id (w : Word I) : IsBraidLike (𝟙 (DiagramCategory.mk w))
  | comp {w w' w'' : Word I}
      (f : DiagramCategory.mk w ⟶ DiagramCategory.mk w') (s : Slice w' w'')
      (hs : s.gen.IsBraidLike) (hf : IsBraidLike f) : IsBraidLike (f ≫ s.hom)

def BraidDiagram (i j : Fin m → I) : Type _ :=
  {f : DiagramCategory.mk (List.ofFn fun a => (i a, -1)) ⟶
    DiagramCategory.mk (List.ofFn fun a => (j a, -1)) // IsBraidLike f}

def BraidDiagram.bot {i j : Fin m → I} (_D : BraidDiagram i j) : Fin m → I := i

def BraidDiagram.top {i j : Fin m → I} (_D : BraidDiagram i j) : Fin m → I := j

def seq (m : ℕ) (ν : I →₀ ℕ) : Set (Fin m → I) :=
  {i | Finset.univ.val.map i = Finsupp.toMultiset ν}

def dotsFamily {α : Type*} (pre post : List α) (mid : List (List α)) : List (List α) :=
  mid.map (pre ++ · ++ post)

abbrev Pol (m : ℕ) (ν : I →₀ ℕ) : Type _ := seq m ν → MvPolynomial (Fin m) ℤ

def permPol (m : ℕ) (ν : I →₀ ℕ) (w : Equiv.Perm (Fin m)) : Pol m ν →+* Pol m ν :=
  RingHom.pi fun j => (rename w).toRingHom.comp (Pi.evalRingHom _ ⟨j.1 ∘ w, by
    show Finset.univ.val.map (j.1 ∘ w) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]; exact j.2⟩)

def symInvariants (m : ℕ) (ν : I →₀ ℕ) : Subring (Pol m ν) :=
  ⨅ w, (permPol m ν w).eqLocus (RingHom.id _)

def augIdeal (m : ℕ) (ν : I →₀ ℕ) : Ideal (symInvariants m ν) :=
  RingHom.ker ((RingHom.pi fun j => constantCoeff.comp (Pi.evalRingHom _ j)).comp
    (symInvariants m ν).subtype)

def psi (I : Type*) (m : ℕ) : FreeAlgebra ℤ (Gen I m) →ₐ[ℤ] (FreeAlgebra ℤ (Gen I m))ᵐᵒᵖ :=
  FreeAlgebra.lift ℤ fun
    | .idem i => .op (ι ℤ (.idem i))
    | .dot a i => .op (ι ℤ (.dot a i))
    | .cross k i => .op (ι ℤ (.cross k (i ∘ sw k)))

open scoped Classical in
def sigma (I : Type*) (m : ℕ) : FreeAlgebra ℤ (Gen I m) →ₐ[ℤ] FreeAlgebra ℤ (Gen I m) :=
  FreeAlgebra.lift ℤ fun
    | .idem i => ι ℤ (.idem (i ∘ Fin.rev))
    | .dot a i => ι ℤ (.dot a.rev (i ∘ Fin.rev))
    | .cross k i => if i (lft k) = i (rgt k) then -ι ℤ (.cross k.rev (i ∘ Fin.rev))
        else ι ℤ (.cross k.rev (i ∘ Fin.rev))

end KLR

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) {m : ℕ}

open scoped Classical in
def klrQ : Matrix I I (MvPolynomial (Fin 2) ℤ) := fun i j =>
  if i = j then 0 else if G.Adj i j then X 0 + X 1 else 1

def klrDot (k : Fin m) (i : Fin m → I) : Hull G.klrQ m ∅ := Hull.gen G.klrQ m ∅ (.dot k i)

open scoped Classical in
def klrCrossing (k : Fin (m - 1)) (i : Fin m → I) : Hull G.klrQ m ∅ :=
  if i (lft k) = i (rgt k) then -Hull.gen G.klrQ m ∅ (.cross k i)
  else Hull.gen G.klrQ m ∅ (.cross k i)

def klrAlgebra (m : ℕ) (ν : I →₀ ℕ) : NonUnitalSubalgebra ℤ (Hull G.klrQ m ∅) :=
  NonUnitalAlgebra.adjoin ℤ {x | ∃ g : Gen I m,
    (match g with | .idem i | .dot _ i | .cross _ i => i) ∈ KLR.seq m ν ∧ x = Hull.gen _ m ∅ g}

open scoped Classical in
def klrRing : NonUnitalSubring (∀ ν : I →₀ ℕ, G.klrAlgebra (Finsupp.degree ν) ν) :=
  NonUnitalSubring.closure (⋃ ν, Set.range (Pi.single ν))

end SimpleGraph

namespace KLR.Flip

variable {I : Type*} {m : ℕ}

private theorem rev_lft (c : Fin (m - 1)) : (lft c.rev).rev = rgt c := by
  ext; simp only [lft, rgt, Fin.val_rev]; have := c.isLt; omega

private theorem rev_rgt (c : Fin (m - 1)) : (rgt c.rev).rev = lft c := by
  ext; simp only [lft, rgt, Fin.val_rev]; have := c.isLt; omega

private theorem sw_rev (c : Fin (m - 1)) (x : Fin m) : sw c x.rev = (sw c.rev x).rev := by
  simp only [sw]
  rw [← Fin.rev_injective.swap_apply, rev_lft, rev_rgt, Equiv.swap_comm]

private theorem comp_sw_rev (ν : Fin m → I) (c : Fin (m - 1)) :
    ν ∘ sw c ∘ Fin.rev = (ν ∘ Fin.rev) ∘ sw c.rev := by
  funext x; simp [sw_rev]

private theorem comp_sw₂_rev (ν : Fin m → I) (c d : Fin (m - 1)) :
    ν ∘ sw c ∘ sw d ∘ Fin.rev = (ν ∘ Fin.rev) ∘ sw c.rev ∘ sw d.rev := by
  funext x; simp [sw_rev]

open scoped Classical in
private def sgn (ν : Fin m → I) (c : Fin (m - 1)) : ℤ := if ν (lft c) = ν (rgt c) then -1 else 1

private theorem sigma_idem (ν : Fin m → I) :
    KLR.sigma I m (ι ℤ (.idem ν)) = ι ℤ (.idem (ν ∘ Fin.rev)) := by
  rw [KLR.sigma, FreeAlgebra.lift_ι_apply]

private theorem sigma_dot (a : Fin m) (ν : Fin m → I) :
    KLR.sigma I m (ι ℤ (.dot a ν)) = ι ℤ (.dot a.rev (ν ∘ Fin.rev)) := by
  rw [KLR.sigma, FreeAlgebra.lift_ι_apply]

private theorem sigma_cross (c : Fin (m - 1)) (ν : Fin m → I) :
    KLR.sigma I m (ι ℤ (.cross c ν)) = sgn ν c • ι ℤ (.cross c.rev (ν ∘ Fin.rev)) := by
  rw [KLR.sigma, FreeAlgebra.lift_ι_apply, sgn]
  split_ifs with h <;> simp [h]

private theorem psi_idem (ν : Fin m → I) :
    KLR.psi I m (ι ℤ (.idem ν)) = MulOpposite.op (ι ℤ (.idem ν)) := by
  rw [KLR.psi, FreeAlgebra.lift_ι_apply]

private theorem psi_dot (a : Fin m) (ν : Fin m → I) :
    KLR.psi I m (ι ℤ (.dot a ν)) = MulOpposite.op (ι ℤ (.dot a ν)) := by
  rw [KLR.psi, FreeAlgebra.lift_ι_apply]

private theorem psi_cross (c : Fin (m - 1)) (ν : Fin m → I) :
    KLR.psi I m (ι ℤ (.cross c ν)) = MulOpposite.op (ι ℤ (.cross c (ν ∘ sw c))) := by
  rw [KLR.psi, FreeAlgebra.lift_ι_apply]

private theorem sgn_mul_self (ν : Fin m → I) (c : Fin (m - 1)) : sgn ν c * sgn ν c = 1 := by
  unfold sgn; split_ifs <;> norm_num

private theorem map_evalMul {A B : Type*} [Ring A] [Algebra ℤ A] [Ring B] [Algebra ℤ B]
    (φ : A →ₐ[ℤ] B) {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (y : Fin n → A) (e : A) :
    φ (evalMul f y e) = evalMul f (fun a => φ (y a)) (φ e) := by
  simp only [evalMul, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_list_prod,
    List.map_ofFn, Function.comp_def, map_pow]

private theorem map_braidRHS {A B : Type*} [Ring A] [Algebra ℤ A] [Ring B] [Algebra ℤ B]
    (φ : A →ₐ[ℤ] B) (f : MvPolynomial (Fin 2) ℤ) (x₀ x₁ x₂ e : A) :
    φ (braidRHS f x₀ x₁ x₂ e) = braidRHS f (φ x₀) (φ x₁) (φ x₂) (φ e) := by
  simp only [braidRHS, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow]

private theorem comp_vec₂ {A B : Type*} (φ : A → B) (x y : A) :
    (fun a => φ (![x, y] a)) = ![φ x, φ y] := by
  funext a
  fin_cases a <;> rfl

private theorem evalMul_rename_swap {A : Type*} [Ring A] [Algebra ℤ A]
    (f : MvPolynomial (Fin 2) ℤ) (x y e : A) (h : Commute x y) :
    evalMul (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f) ![x, y] e =
      evalMul f ![y, x] e := by
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap _ _).injective
  unfold evalMul
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain _ hinj]
  congr 2
  have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s 0 = s 1 := by
    have := Finsupp.mapDomain_apply hinj s 1; rwa [Equiv.swap_apply_right] at this
  have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s 1 = s 0 := by
    have := Finsupp.mapDomain_apply hinj s 0; rwa [Equiv.swap_apply_left] at this
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, h0, h1]
  exact (h.pow_pow _ _).eq

private theorem braidRHS_swap {A : Type*} [Ring A] [Algebra ℤ A] (f : MvPolynomial (Fin 2) ℤ)
    (x₀ x₁ x₂ e : A) (h : Commute x₀ x₂) :
    braidRHS f x₀ x₁ x₂ e = braidRHS f x₂ x₁ x₀ e := by
  unfold braidRHS
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [show s 0 - 1 - (s 0 - 1 - p) = p by omega, (h.pow_pow _ _).eq]

private theorem mul_rev4 {A : Type*} [Monoid A] {a b c d : A} (hab : Commute a b)
    (hac : Commute a c) (hbc : Commute b c) (had : Commute a d) (hbd : Commute b d)
    (hcd : Commute c d) : d * (c * (b * a)) = a * b * c * d := by
  rw [(Commute.mul_right hcd.symm (Commute.mul_right hbd.symm had.symm)).eq,
    (Commute.mul_right hbc.symm hac.symm).eq, hab.symm.eq]

private theorem evalMul_op {A : Type*} [Ring A] [Algebra ℤ A] (f : MvPolynomial (Fin 2) ℤ)
    (x y e : A) (hxy : Commute x y) (hxe : Commute x e) (hye : Commute y e) :
    evalMul f ![MulOpposite.op x, MulOpposite.op y] (MulOpposite.op e) =
      MulOpposite.op (evalMul f ![x, y] e) := by
  unfold evalMul
  rw [Finset.op_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, MulOpposite.algebraMap_apply]
  apply MulOpposite.unop_injective
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, MulOpposite.unop_mul,
    MulOpposite.unop_pow, MulOpposite.unop_op]
  rw [Algebra.commutes (coeff s f) (_ * _ * e)]
  congr 1
  rw [← mul_assoc, ← (hye.pow_left _).eq, mul_assoc, ← (hxe.pow_left _).eq, ← mul_assoc,
    ← (hxy.pow_pow _ _).eq]

private theorem braidRHS_op {A : Type*} [Ring A] [Algebra ℤ A] (f : MvPolynomial (Fin 2) ℤ)
    (x₀ x₁ x₂ e : A) (h01 : Commute x₀ x₁) (h02 : Commute x₀ x₂) (h12 : Commute x₁ x₂)
    (h0e : Commute x₀ e) (h1e : Commute x₁ e) (h2e : Commute x₂ e) :
    braidRHS f (MulOpposite.op x₀) (MulOpposite.op x₁) (MulOpposite.op x₂) (MulOpposite.op e) =
      MulOpposite.op (braidRHS f x₀ x₁ x₂ e) := by
  unfold braidRHS
  simp only [Finset.op_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, MulOpposite.algebraMap_apply]
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op]
  rw [Algebra.commutes (coeff s f) (_ * _ * _ * e)]
  congr 1
  exact mul_rev4 (h02.pow_pow _ _) (h01.pow_pow _ _) (h12.symm.pow_pow _ _) (h0e.pow_left _)
    (h2e.pow_left _) (h1e.pow_left _)

private theorem rev_lft' (c : Fin (m - 1)) : (lft c).rev = rgt c.rev := by
  rw [← rev_rgt c, Fin.rev_rev]

private theorem rev_rgt' (c : Fin (m - 1)) : (rgt c).rev = lft c.rev := by
  rw [← rev_lft c, Fin.rev_rev]

private theorem lft_ne_rgt (c : Fin (m - 1)) : lft c ≠ rgt c := by
  simp [lft, rgt, Fin.ext_iff]

private theorem sw_lft (c : Fin (m - 1)) : sw c (lft c) = rgt c := Equiv.swap_apply_left _ _

private theorem sw_rgt (c : Fin (m - 1)) : sw c (rgt c) = lft c := Equiv.swap_apply_right _ _

private theorem sw_sw (c : Fin (m - 1)) (x : Fin m) : sw c (sw c x) = x :=
  Equiv.swap_apply_self _ _ _

private theorem comp_sw_sw (ν : Fin m → I) (c : Fin (m - 1)) : (ν ∘ sw c) ∘ sw c = ν := by
  funext x; simp [sw_sw]

private theorem sw_of_ne (c : Fin (m - 1)) {x : Fin m} (h1 : x.1 ≠ c.1) (h2 : x.1 ≠ c.1 + 1) :
    sw c x = x :=
  Equiv.swap_apply_of_ne_of_ne (by simpa [lft, Fin.ext_iff] using h1)
    (by simpa [rgt, Fin.ext_iff] using h2)

private theorem sgn_comp_sw (ν : Fin m → I) (c : Fin (m - 1)) : sgn (ν ∘ sw c) c = sgn ν c := by
  unfold sgn
  rw [Function.comp_apply, Function.comp_apply, sw_lft, sw_rgt]
  by_cases h : ν (lft c) = ν (rgt c)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem rev_sw (c : Fin (m - 1)) (a : Fin m) : (sw c a).rev = sw c.rev a.rev := by
  rw [← Fin.rev_rev (sw c.rev a.rev), ← sw_rev, Fin.rev_rev]

open scoped Classical in
private def sgnOf (x y : I) : ℤ := if x = y then -1 else 1

private theorem sgn_eq (ν : Fin m → I) (c : Fin (m - 1)) :
    sgn ν c = sgnOf (ν (lft c)) (ν (rgt c)) := rfl

private theorem sgnOf_comm (x y : I) : sgnOf x y = sgnOf y x := by
  unfold sgnOf; by_cases h : x = y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem comp_rev_injective : Function.Injective (fun ν : Fin m → I => ν ∘ Fin.rev) := by
  intro ν ν' h
  funext a
  simpa using congrFun h a.rev

private theorem sgn_comp_rev (ν : Fin m → I) (c : Fin (m - 1)) :
    sgn (ν ∘ Fin.rev) c.rev = sgn ν c := by
  rw [sgn_eq, sgn_eq, Function.comp_apply, Function.comp_apply, rev_lft, rev_rgt, sgnOf_comm]

private theorem sw_val (c : Fin (m - 1)) (x : Fin m) :
    (sw c x).1 = if x.1 = c.1 then c.1 + 1 else if x.1 = c.1 + 1 then c.1 else x.1 := by
  have e1 : x = lft c ↔ x.1 = c.1 := by simp [lft, Fin.ext_iff]
  have e2 : x = rgt c ↔ x.1 = c.1 + 1 := by simp [rgt, Fin.ext_iff]
  simp only [sw, Equiv.swap_apply_def, e1, e2]
  split_ifs <;> simp [lft, rgt]

private theorem sw_braid (c d : Fin (m - 1)) (h : d.1 = c.1 + 1) (x : Fin m) :
    sw d (sw c (sw d x)) = sw c (sw d (sw c x)) := by
  apply Fin.ext
  rw [sw_val d, sw_val c, sw_val d, sw_val c, sw_val d, sw_val c]
  generalize x.1 = v
  rw [h]
  generalize c.1 = w
  split_ifs <;> omega

private theorem comp_sw_far (ν : Fin m → I) (c d : Fin (m - 1))
    (h : c.1 + 1 < d.1 ∨ d.1 + 1 < c.1) : ν ∘ sw c ∘ sw d = ν ∘ sw d ∘ sw c := by
  funext x
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  rw [sw_val c, sw_val d, sw_val d, sw_val c]
  generalize x.1 = v
  generalize c.1 = w at *
  generalize d.1 = w' at *
  split_ifs <;> omega

section

variable (Q : Matrix I I (MvPolynomial (Fin 2) ℤ))

private abbrev sigmaMk : FreeAlgebra ℤ (Gen I m) →ₐ[ℤ] Hull Q m ∅ :=
  (RingQuot.mkAlgHom ℤ _).comp (KLR.sigma I m)

private abbrev psiMk : FreeAlgebra ℤ (Gen I m) →ₐ[ℤ] (Hull Q m ∅)ᵐᵒᵖ :=
  (AlgHom.op (RingQuot.mkAlgHom ℤ _)).comp (KLR.psi I m)

private theorem sigmaMk_idem (ν : Fin m → I) :
    sigmaMk Q (ι ℤ (.idem ν)) = Hull.gen Q m ∅ (.idem (ν ∘ Fin.rev)) := by
  rw [AlgHom.comp_apply, sigma_idem]; rfl

private theorem sigmaMk_dot (a : Fin m) (ν : Fin m → I) :
    sigmaMk Q (ι ℤ (.dot a ν)) = Hull.gen Q m ∅ (.dot a.rev (ν ∘ Fin.rev)) := by
  rw [AlgHom.comp_apply, sigma_dot]; rfl

private theorem sigmaMk_cross (c : Fin (m - 1)) (ν : Fin m → I) :
    sigmaMk Q (ι ℤ (.cross c ν)) = sgn ν c • Hull.gen Q m ∅ (.cross c.rev (ν ∘ Fin.rev)) := by
  rw [AlgHom.comp_apply, sigma_cross, map_zsmul]; rfl

private theorem psiMk_idem (ν : Fin m → I) :
    psiMk Q (ι ℤ (.idem ν)) = MulOpposite.op (Hull.gen Q m ∅ (.idem ν)) := by
  rw [AlgHom.comp_apply, psi_idem]; rfl

private theorem psiMk_dot (a : Fin m) (ν : Fin m → I) :
    psiMk Q (ι ℤ (.dot a ν)) = MulOpposite.op (Hull.gen Q m ∅ (.dot a ν)) := by
  rw [AlgHom.comp_apply, psi_dot]; rfl

private theorem psiMk_cross (c : Fin (m - 1)) (ν : Fin m → I) :
    psiMk Q (ι ℤ (.cross c ν)) = MulOpposite.op (Hull.gen Q m ∅ (.cross c (ν ∘ sw c))) := by
  rw [AlgHom.comp_apply, psi_cross]; rfl

private theorem mk_ι (g : Gen I m) : RingQuot.mkAlgHom ℤ
    (fun a b => Rel Q a b ∨ a ∈ (∅ : Set (FreeAlgebra ℤ (Gen I m))) ∧ b = 0) (ι ℤ g) =
      Hull.gen Q m ∅ g := rfl

private theorem gen_rel {x y : FreeAlgebra ℤ (Gen I m)} (h : Rel Q x y) :
    RingQuot.mkAlgHom ℤ (fun a b => Rel Q a b ∨ a ∈ (∅ : Set (FreeAlgebra ℤ (Gen I m))) ∧ b = 0)
      x = RingQuot.mkAlgHom ℤ _ y :=
  RingQuot.mkAlgHom_rel ℤ (Or.inl h)

private theorem gen_dot_comm (a b : Fin m) (ν : Fin m → I) :
    Commute (Hull.gen Q m ∅ (.dot a ν)) (Hull.gen Q m ∅ (.dot b ν)) := by
  have := gen_rel Q (Rel.dot_comm a b ν)
  simp only [map_mul, mk_ι] at this
  exact this

private theorem gen_dot_idem (a : Fin m) (ν : Fin m → I) :
    Commute (Hull.gen Q m ∅ (.dot a ν)) (Hull.gen Q m ∅ (.idem ν)) := by
  have hd := gen_rel Q (Rel.dot a ν)
  have he := gen_rel Q (Rel.idem ν ν)
  simp only [map_mul, mk_ι, if_true] at hd he
  have h1 : Hull.gen Q m ∅ (.dot a ν) * Hull.gen Q m ∅ (.idem ν) = Hull.gen Q m ∅ (.dot a ν) := by
    conv_lhs => rw [hd]
    rw [mul_assoc, he, ← hd]
  have h2 : Hull.gen Q m ∅ (.idem ν) * Hull.gen Q m ∅ (.dot a ν) = Hull.gen Q m ∅ (.dot a ν) := by
    conv_lhs => rw [hd]
    rw [← mul_assoc, ← mul_assoc, he, ← hd]
  show _ * _ = _ * _
  rw [h1, h2]

private theorem sigma_rel
    (hQ : ∀ a b, Q a b = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q b a))
    {x y : FreeAlgebra ℤ (Gen I m)} (h : Rel Q x y) : sigmaMk Q x = sigmaMk Q y := by
  cases h with
  | idem ν ν' =>
    have := gen_rel Q (Rel.idem (ν ∘ Fin.rev) (ν' ∘ Fin.rev))
    simp only [map_mul, mk_ι] at this
    rw [map_mul, sigmaMk_idem, sigmaMk_idem]
    refine this.trans ?_
    by_cases hν : ν = ν'
    · subst hν; rw [if_pos rfl, if_pos rfl, sigmaMk_idem]; rfl
    · rw [if_neg (comp_rev_injective.ne hν), if_neg hν, map_zero, map_zero]
  | dot a ν =>
    have := gen_rel Q (Rel.dot a.rev (ν ∘ Fin.rev))
    simp only [map_mul, mk_ι] at this
    simpa only [map_mul, sigmaMk_idem, sigmaMk_dot] using this
  | cross c ν =>
    have := gen_rel Q (Rel.cross c.rev (ν ∘ Fin.rev))
    rw [← comp_sw_rev] at this
    simp only [map_mul, mk_ι] at this
    simp only [map_mul, sigmaMk_idem, sigmaMk_cross, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ this
  | dot_comm a b ν =>
    simpa only [map_mul, sigmaMk_dot] using (gen_dot_comm Q a.rev b.rev (ν ∘ Fin.rev)).eq
  | quad c ν =>
    have := gen_rel Q (Rel.quad c.rev (ν ∘ Fin.rev))
    rw [← comp_sw_rev, map_mul, map_evalMul, comp_vec₂] at this
    simp only [mk_ι] at this
    rw [map_mul, sigmaMk_cross, sigmaMk_cross, sgn_comp_sw, smul_mul_smul_comm, sgn_mul_self,
      one_smul, map_evalMul, comp_vec₂, sigmaMk_dot, sigmaMk_dot, sigmaMk_idem]
    refine this.trans ?_
    simp only [Function.comp_apply, rev_lft, rev_rgt]
    rw [rev_lft', rev_rgt', hQ (ν (lft c)), evalMul_rename_swap _ _ _ _ (gen_dot_comm Q _ _ _)]
  | far c d ν h =>
    have h' : c.rev.1 + 1 < d.rev.1 ∨ d.rev.1 + 1 < c.rev.1 := by
      simp only [Fin.val_rev]; have := c.isLt; have := d.isLt; omega
    have := gen_rel Q (Rel.far c.rev d.rev (ν ∘ Fin.rev) h')
    rw [← comp_sw_rev, ← comp_sw_rev] at this
    simp only [map_mul, mk_ι] at this
    have e1 : sgn (ν ∘ sw d) c = sgn ν c := by
      rw [sgn_eq, sgn_eq, Function.comp_apply, Function.comp_apply, sw_of_ne d, sw_of_ne d] <;>
        simp only [lft, rgt] <;> omega
    have e2 : sgn (ν ∘ sw c) d = sgn ν d := by
      rw [sgn_eq, sgn_eq, Function.comp_apply, Function.comp_apply, sw_of_ne c, sw_of_ne c] <;>
        simp only [lft, rgt] <;> omega
    rw [map_mul, map_mul, sigmaMk_cross, sigmaMk_cross, sigmaMk_cross, sigmaMk_cross, e1, e2,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (sgn ν d)]
    exact congrArg _ this
  | braid c d ν h =>
    have h' : c.rev.1 = d.rev.1 + 1 := by
      simp only [Fin.val_rev]; have := d.isLt; omega
    have := gen_rel Q (Rel.braid d.rev c.rev (ν ∘ Fin.rev) h')
    rw [← comp_sw_rev, ← comp_sw_rev] at this
    have hrl : rgt c = lft d := Fin.ext (by simp only [lft, rgt]; omega)
    have hd : sw d (lft c) = lft c := sw_of_ne d (by simp only [lft]; omega)
      (by simp only [lft]; omega)
    have hc : sw c (rgt d) = rgt d := sw_of_ne c (by simp only [rgt]; omega)
      (by simp only [rgt]; omega)
    have hl : lft c.rev = rgt d.rev := Fin.ext (by simp only [lft, rgt, Fin.val_rev]; omega)
    have hd2 : sw d (rgt c) = rgt d := by rw [hrl, sw_lft]
    rw [← comp_sw₂_rev, ← comp_sw₂_rev] at this
    simp only [map_sub, map_mul, mk_ι, apply_ite (RingQuot.mkAlgHom ℤ _), map_zero,
      map_braidRHS] at this
    have e1 : sgn (ν ∘ sw d ∘ sw c) d = sgnOf (ν (lft c)) (ν (rgt c)) := by
      rw [sgn_eq]; simp only [Function.comp_apply, ← hrl, sw_rgt, hd, hc]
    have e2 : sgn (ν ∘ sw d) c = sgnOf (ν (lft c)) (ν (rgt d)) := by
      rw [sgn_eq]; simp only [Function.comp_apply, hd, hd2]
    have e3 : sgn ν d = sgnOf (ν (rgt c)) (ν (rgt d)) := by
      rw [sgn_eq, ← hrl]
    have e4 : sgn (ν ∘ sw c ∘ sw d) c = sgnOf (ν (rgt c)) (ν (rgt d)) := by
      rw [sgn_eq]; simp only [Function.comp_apply, sw_lft, hd, hc, hd2]
    have e5 : sgn (ν ∘ sw c) d = sgnOf (ν (lft c)) (ν (rgt d)) := by
      rw [sgn_eq]; simp only [Function.comp_apply, ← hrl, sw_rgt, hc]
    simp only [map_sub, map_mul, sigmaMk_cross]
    rw [e1, e2, e3, e4, e5, sgn_eq ν c]
    simp only [smul_mul_smul_comm]
    rw [show sgnOf (ν (rgt c)) (ν (rgt d)) * sgnOf (ν (lft c)) (ν (rgt d)) *
        sgnOf (ν (lft c)) (ν (rgt c)) = sgnOf (ν (lft c)) (ν (rgt c)) *
          sgnOf (ν (lft c)) (ν (rgt d)) * sgnOf (ν (rgt c)) (ν (rgt d)) by ring, ← zsmul_sub]
    have this' := congrArg Neg.neg this
    rw [neg_sub] at this'
    refine (congrArg (fun x => (sgnOf (ν (lft c)) (ν (rgt c)) * sgnOf (ν (lft c)) (ν (rgt d)) *
      sgnOf (ν (rgt c)) (ν (rgt d))) • x) this').trans ?_
    simp only [apply_ite (sigmaMk Q), map_zero, map_braidRHS, sigmaMk_dot, sigmaMk_idem,
      Function.comp_apply, rev_lft', rev_rgt', Fin.rev_rev]
    split_ifs with h1 h2 h2 <;> simp only [rev_lft, rev_rgt] at h1
    · have hs : sgnOf (ν (lft c)) (ν (rgt c)) * sgnOf (ν (lft c)) (ν (rgt d)) *
          sgnOf (ν (rgt c)) (ν (rgt d)) = -1 := by
        unfold sgnOf; rw [← h2]
        by_cases h3 : ν (lft c) = ν (rgt c)
        · simp [h3]
        · simp [h3, Ne.symm h3]
      rw [hs, neg_smul, one_smul, neg_neg, h2, ← hrl, hl,
        braidRHS_swap _ _ _ _ _ (gen_dot_comm Q _ _ _)]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [neg_zero, zsmul_zero]
  | mixed c a ν =>
    have := gen_rel Q (Rel.mixed c.rev a.rev (ν ∘ Fin.rev))
    rw [← comp_sw_rev, ← rev_sw] at this
    simp only [map_mul, map_sub, map_neg, mk_ι, apply_ite (RingQuot.mkAlgHom ℤ _), map_zero,
      Function.comp_apply, rev_lft, rev_rgt] at this
    rw [map_sub, map_mul, map_mul, sigmaMk_cross, sigmaMk_dot, sigmaMk_dot, smul_mul_assoc,
      mul_smul_comm]
    rw [← zsmul_sub]
    refine (congrArg _ this).trans ?_
    have hl : a.rev = lft c.rev ↔ a = rgt c := by rw [Fin.rev_eq_iff, rev_lft]
    have hr : a.rev = rgt c.rev ↔ a = lft c := by rw [Fin.rev_eq_iff, rev_rgt]
    simp only [apply_ite (sigmaMk Q), map_neg, map_zero, sigmaMk_idem, hl, hr, sgn_eq, sgnOf]
    by_cases hν : ν (lft c) = ν (rgt c)
    · have hlr := lft_ne_rgt c
      by_cases ha : a = lft c
      · subst ha; simp [hν, hlr, rev_lft, rev_rgt]
      · by_cases hb : a = rgt c
        · subst hb; simp [hν, ha, rev_lft, rev_rgt]
        · simp [hν, ha, hb, rev_lft, rev_rgt]
    · simp [hν, Ne.symm hν, rev_lft, rev_rgt]

private theorem psi_rel {x y : FreeAlgebra ℤ (Gen I m)} (h : Rel Q x y) :
    psiMk Q x = psiMk Q y := by
  cases h with
  | idem ν ν' =>
    have := gen_rel Q (Rel.idem ν' ν)
    simp only [map_mul, mk_ι] at this
    rw [map_mul, psiMk_idem, psiMk_idem, ← MulOpposite.op_mul, this]
    by_cases hν : ν = ν'
    · subst hν; simp only [↓reduceIte, psiMk_idem, mk_ι]
    · rw [if_neg (Ne.symm hν), if_neg hν, map_zero, map_zero, MulOpposite.op_zero]
  | dot a ν =>
    have := gen_rel Q (Rel.dot a ν)
    simp only [map_mul, mk_ι] at this
    rw [map_mul, map_mul, psiMk_idem, psiMk_dot, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← mul_assoc]
    exact congrArg MulOpposite.op this
  | cross c ν =>
    have := gen_rel Q (Rel.cross c (ν ∘ sw c))
    rw [comp_sw_sw] at this
    simp only [map_mul, mk_ι] at this
    rw [map_mul, map_mul, psiMk_idem, psiMk_idem, psiMk_cross, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul, ← mul_assoc]
    exact congrArg MulOpposite.op this
  | dot_comm a b ν =>
    rw [map_mul, map_mul, psiMk_dot, psiMk_dot, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (gen_dot_comm Q a b ν).eq.symm
  | quad c ν =>
    have := gen_rel Q (Rel.quad c ν)
    rw [map_mul, map_evalMul, comp_vec₂] at this
    simp only [mk_ι] at this
    rw [map_mul, psiMk_cross, psiMk_cross, comp_sw_sw, ← MulOpposite.op_mul, map_evalMul,
      comp_vec₂, psiMk_dot, psiMk_dot, psiMk_idem,
      evalMul_op _ _ _ _ (gen_dot_comm Q _ _ _) (gen_dot_idem Q _ _) (gen_dot_idem Q _ _)]
    exact congrArg MulOpposite.op this
  | far c d ν h =>
    have h' : d.1 + 1 < c.1 ∨ c.1 + 1 < d.1 := h.symm
    have hμ : (ν ∘ sw d) ∘ sw c = (ν ∘ sw c) ∘ sw d := comp_sw_far ν d c h'
    have := gen_rel Q (Rel.far d c ((ν ∘ sw d) ∘ sw c) h')
    have e2 : ((ν ∘ sw d) ∘ sw c) ∘ sw d = ν ∘ sw c := by rw [hμ, comp_sw_sw]
    rw [comp_sw_sw, e2] at this
    simp only [map_mul, mk_ι] at this
    rw [map_mul, map_mul, psiMk_cross, psiMk_cross, psiMk_cross, psiMk_cross,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← hμ]
    exact congrArg MulOpposite.op this
  | braid c d ν h =>
    have hrl : rgt c = lft d := Fin.ext (by simp only [lft, rgt]; omega)
    have hd : sw d (lft c) = lft c := sw_of_ne d (by simp only [lft]; omega)
      (by simp only [lft]; omega)
    have hc : sw c (rgt d) = rgt d := sw_of_ne c (by simp only [rgt]; omega)
      (by simp only [rgt]; omega)
    have f1 : ((ν ∘ sw d ∘ sw c) ∘ sw d) ∘ sw d ∘ sw c = ν ∘ sw d := by
      funext x; simp only [Function.comp_apply, sw_sw]
    have f2 : ((ν ∘ sw d ∘ sw c) ∘ sw d) ∘ sw d = (ν ∘ sw d) ∘ sw c := by
      funext x; simp only [Function.comp_apply, sw_sw]
    have f3 : ((ν ∘ sw d ∘ sw c) ∘ sw d) ∘ sw c ∘ sw d = ν ∘ sw c := by
      funext x; simp only [Function.comp_apply, sw_braid c d h, sw_sw]
    have f4 : ((ν ∘ sw d ∘ sw c) ∘ sw d) ∘ sw c = (ν ∘ sw c) ∘ sw d := by
      funext x; simp only [Function.comp_apply, sw_braid c d h, sw_sw]
    have hb : (ν ∘ sw c ∘ sw d) ∘ sw c = (ν ∘ sw d ∘ sw c) ∘ sw d := by
      funext x; simp only [Function.comp_apply, sw_braid c d h]
    have := gen_rel Q (Rel.braid c d ((ν ∘ sw d ∘ sw c) ∘ sw d) h)
    rw [f1, f2, f3, f4] at this
    simp only [map_sub, map_mul, mk_ι] at this
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, psiMk_cross, psiMk_cross, psiMk_cross,
      psiMk_cross, psiMk_cross, psiMk_cross, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, hb, ← mul_assoc,
      ← mul_assoc, this]
    have hμl : ((ν ∘ sw d ∘ sw c) ∘ sw d) (lft c) = ν (rgt d) := by
      simp only [Function.comp_apply, hd, sw_lft, hrl]
    have hμr : ((ν ∘ sw d ∘ sw c) ∘ sw d) (rgt d) = ν (lft c) := by
      simp only [Function.comp_apply, sw_rgt, ← hrl, hd]
    by_cases hν : ν (lft c) = ν (rgt d)
    · have hμν : (ν ∘ sw d ∘ sw c) ∘ sw d = ν := by
        funext x
        have key : sw d (sw c (sw d x)) = x ∨ (x = lft c ∧ sw d (sw c (sw d x)) = rgt d) ∨
            (x = rgt d ∧ sw d (sw c (sw d x)) = lft c) := by
          simp only [Fin.ext_iff]
          rw [sw_val d, sw_val c, sw_val d]
          simp only [lft, rgt]
          generalize x.1 = v
          rw [h]
          generalize c.1 = w
          split_ifs <;> omega
        simp only [Function.comp_apply]
        rcases key with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]
        · rw [h2, h1, hν]
        · rw [h2, h1, hν]
      rw [hμν, if_pos hν, map_braidRHS, map_braidRHS, psiMk_dot, psiMk_dot, psiMk_dot,
        psiMk_idem, braidRHS_op _ _ _ _ _ (gen_dot_comm Q _ _ _) (gen_dot_comm Q _ _ _)
          (gen_dot_comm Q _ _ _) (gen_dot_idem Q _ _) (gen_dot_idem Q _ _) (gen_dot_idem Q _ _)]
      simp only [mk_ι]
    · rw [hμl, hμr, if_neg (fun h' => hν h'.symm), if_neg hν, map_zero, map_zero,
        MulOpposite.op_zero]
  | mixed c a ν =>
    have := gen_rel Q (Rel.mixed c (sw c a) (ν ∘ sw c))
    rw [sw_sw, comp_sw_sw] at this
    simp only [map_sub, map_mul, mk_ι] at this
    rw [map_sub, map_mul, map_mul, psiMk_cross, psiMk_dot, psiMk_dot, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← neg_sub, this]
    have hcond : (ν ∘ sw c) (lft c) = (ν ∘ sw c) (rgt c) ↔ ν (lft c) = ν (rgt c) := by
      simp only [Function.comp_apply, sw_lft, sw_rgt]; exact eq_comm
    by_cases hν : ν (lft c) = ν (rgt c)
    · have hνs : ν ∘ sw c = ν := by
        funext x
        simp only [Function.comp_apply, sw, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hν]
        · rw [h2, hν]
        · rfl
      have hlr := lft_ne_rgt c
      rw [if_pos (hcond.2 hν), if_pos hν, hνs]
      by_cases ha : a = lft c
      · subst ha
        rw [sw_lft, if_neg hlr.symm, if_pos rfl, if_pos rfl, map_neg, psiMk_idem, mk_ι,
          MulOpposite.op_neg]
      · by_cases hb : a = rgt c
        · subst hb
          rw [sw_rgt, if_pos rfl, if_neg ha, if_pos rfl, map_neg, neg_neg, psiMk_idem,
            mk_ι]
        · have hs : sw c a = a := Equiv.swap_apply_of_ne_of_ne ha hb
          rw [hs, if_neg ha, if_neg hb, map_zero, neg_zero, map_zero,
            MulOpposite.op_zero]
    · rw [if_neg (mt hcond.1 hν), if_neg hν, map_zero, neg_zero, map_zero, MulOpposite.op_zero]

end

end KLR.Flip

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (m : ℕ)

private theorem klrQ_swap (a b : I) :
    G.klrQ a b = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (G.klrQ b a) := by
  simp only [SimpleGraph.klrQ]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases hab : G.Adj a b
    · rw [if_pos hab, if_pos hab.symm]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    · rw [if_neg hab, if_neg fun h' => hab h'.symm]
      simp

def klrHullPsiHom : Hull G.klrQ m ∅ →ₐ[ℤ] (Hull G.klrQ m ∅)ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℤ ⟨KLR.Flip.psiMk G.klrQ, fun ⦃_ _⦄ h => by
    rcases h with h | ⟨h, -⟩
    · exact KLR.Flip.psi_rel _ h
    · exact absurd h (Set.notMem_empty _)⟩

def klrHullSigmaHom : Hull G.klrQ m ∅ →ₐ[ℤ] Hull G.klrQ m ∅ :=
  RingQuot.liftAlgHom ℤ ⟨KLR.Flip.sigmaMk G.klrQ, fun ⦃_ _⦄ h => by
    rcases h with h | ⟨h, -⟩
    · exact KLR.Flip.sigma_rel _ (klrQ_swap G) h
    · exact absurd h (Set.notMem_empty _)⟩

private theorem psiHom_gen (g : Gen I m) :
    G.klrHullPsiHom m (Hull.gen _ m ∅ g) = KLR.Flip.psiMk _ (ι ℤ g) :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _

private theorem sigmaHom_gen (g : Gen I m) :
    G.klrHullSigmaHom m (Hull.gen _ m ∅ g) = KLR.Flip.sigmaMk _ (ι ℤ g) :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _

private theorem psiHom_psiHom (x : Hull G.klrQ m ∅) :
    (G.klrHullPsiHom m (G.klrHullPsiHom m x).unop).unop = x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ _ x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  | grade1 g =>
    change (G.klrHullPsiHom m (G.klrHullPsiHom m (Hull.gen _ m ∅ g)).unop).unop = Hull.gen _ m ∅ g
    rw [psiHom_gen]
    cases g with
    | idem ν => rw [KLR.Flip.psiMk_idem, MulOpposite.unop_op, psiHom_gen, KLR.Flip.psiMk_idem,
        MulOpposite.unop_op]
    | dot a ν => rw [KLR.Flip.psiMk_dot, MulOpposite.unop_op, psiHom_gen, KLR.Flip.psiMk_dot,
        MulOpposite.unop_op]
    | cross c ν => rw [KLR.Flip.psiMk_cross, MulOpposite.unop_op, psiHom_gen,
        KLR.Flip.psiMk_cross, MulOpposite.unop_op, KLR.Flip.comp_sw_sw]
  | add a b ha hb => rw [map_add, map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add,
      ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul,
      ha, hb]

private theorem sigmaHom_sigmaHom (x : Hull G.klrQ m ∅) :
    G.klrHullSigmaHom m (G.klrHullSigmaHom m x) = x := by
  have key : (G.klrHullSigmaHom m).comp (G.klrHullSigmaHom m) = AlgHom.id ℤ _ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext g
    change G.klrHullSigmaHom m (G.klrHullSigmaHom m (Hull.gen _ m ∅ g)) = Hull.gen _ m ∅ g
    rw [sigmaHom_gen]
    cases g with
    | idem ν =>
      rw [KLR.Flip.sigmaMk_idem, sigmaHom_gen, KLR.Flip.sigmaMk_idem]
      congr 2; funext x; simp
    | dot a ν =>
      rw [KLR.Flip.sigmaMk_dot, sigmaHom_gen, KLR.Flip.sigmaMk_dot]
      congr 2
      · exact Fin.rev_rev a
      · funext x; simp
    | cross c ν =>
      rw [KLR.Flip.sigmaMk_cross, map_zsmul, sigmaHom_gen, KLR.Flip.sigmaMk_cross, smul_smul,
        KLR.Flip.sgn_comp_rev, KLR.Flip.sgn_mul_self, one_smul]
      congr 2
      · exact Fin.rev_rev c
      · funext x; simp
  exact congrArg (fun φ : Hull G.klrQ m ∅ →ₐ[ℤ] Hull G.klrQ m ∅ => φ x) key

private theorem psiHom_sigmaHom (x : Hull G.klrQ m ∅) :
    (G.klrHullPsiHom m (G.klrHullSigmaHom m x)).unop =
      G.klrHullSigmaHom m (G.klrHullPsiHom m x).unop := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ _ x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op, AlgHom.commutes]
  | grade1 g =>
    change (G.klrHullPsiHom m (G.klrHullSigmaHom m (Hull.gen _ m ∅ g))).unop =
      G.klrHullSigmaHom m (G.klrHullPsiHom m (Hull.gen _ m ∅ g)).unop
    cases g with
    | idem ν => simp only [psiHom_gen, sigmaHom_gen, KLR.Flip.psiMk_idem, KLR.Flip.sigmaMk_idem,
        MulOpposite.unop_op]
    | dot a ν => simp only [psiHom_gen, sigmaHom_gen, KLR.Flip.psiMk_dot, KLR.Flip.sigmaMk_dot,
        MulOpposite.unop_op]
    | cross c ν =>
      simp only [psiHom_gen, sigmaHom_gen, KLR.Flip.psiMk_cross, KLR.Flip.sigmaMk_cross,
        map_zsmul, MulOpposite.unop_smul, MulOpposite.unop_op, KLR.Flip.sgn_comp_sw]
      rw [show (ν ∘ sw c) ∘ Fin.rev = (ν ∘ Fin.rev) ∘ sw c.rev from KLR.Flip.comp_sw_rev ν c]
  | add a b ha hb => rw [map_add, map_add, map_add, MulOpposite.unop_add, ha, hb, map_add,
      MulOpposite.unop_add, map_add]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, MulOpposite.unop_mul, ha, hb, map_mul,
      MulOpposite.unop_mul, map_mul]

private theorem seq_comp_perm {ν : I →₀ ℕ} {i : Fin m → I} (h : i ∈ KLR.seq m ν)
    (e : Equiv.Perm (Fin m)) : i ∘ e ∈ KLR.seq m ν := by
  show Finset.univ.val.map (i ∘ e) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]; exact h

private theorem psiHom_mem {ν : I →₀ ℕ} {x : Hull G.klrQ m ∅} (hx : x ∈ G.klrAlgebra m ν) :
    (G.klrHullPsiHom m x).unop ∈ G.klrAlgebra m ν := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [psiHom_gen]
    cases g with
    | idem i => rw [KLR.Flip.psiMk_idem, MulOpposite.unop_op]
                exact NonUnitalAlgebra.subset_adjoin ℤ ⟨.idem i, hg, rfl⟩
    | dot a i => rw [KLR.Flip.psiMk_dot, MulOpposite.unop_op]
                 exact NonUnitalAlgebra.subset_adjoin ℤ ⟨.dot a i, hg, rfl⟩
    | cross c i => rw [KLR.Flip.psiMk_cross, MulOpposite.unop_op]
                   exact NonUnitalAlgebra.subset_adjoin ℤ
                     ⟨.cross c (i ∘ sw c), seq_comp_perm m hg (sw c), rfl⟩
  | add x y _ _ hx hy => rw [map_add, MulOpposite.unop_add]; exact add_mem hx hy
  | zero => rw [map_zero, MulOpposite.unop_zero]; exact zero_mem _
  | mul x y _ _ hx hy => rw [map_mul, MulOpposite.unop_mul]; exact mul_mem hy hx
  | smul r x _ hx => rw [map_zsmul, MulOpposite.unop_smul]; exact SMulMemClass.smul_mem r hx

private theorem sigmaHom_mem {ν : I →₀ ℕ} {x : Hull G.klrQ m ∅} (hx : x ∈ G.klrAlgebra m ν) :
    G.klrHullSigmaHom m x ∈ G.klrAlgebra m ν := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [sigmaHom_gen]
    cases g with
    | idem i =>
      rw [KLR.Flip.sigmaMk_idem]
      exact NonUnitalAlgebra.subset_adjoin ℤ ⟨.idem (i ∘ Fin.rev),
        seq_comp_perm m hg Fin.revPerm, rfl⟩
    | dot a i =>
      rw [KLR.Flip.sigmaMk_dot]
      exact NonUnitalAlgebra.subset_adjoin ℤ ⟨.dot a.rev (i ∘ Fin.rev),
        seq_comp_perm m hg Fin.revPerm, rfl⟩
    | cross c i =>
      rw [KLR.Flip.sigmaMk_cross]
      exact zsmul_mem (show Hull.gen G.klrQ m ∅ (.cross c.rev (i ∘ Fin.rev)) ∈
        G.klrAlgebra m ν from NonUnitalAlgebra.subset_adjoin ℤ ⟨.cross c.rev (i ∘ Fin.rev),
          seq_comp_perm m hg Fin.revPerm, rfl⟩) _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | zero => rw [map_zero]; exact zero_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | smul r x _ hx => rw [map_zsmul]; exact SMulMemClass.smul_mem r hx

def klrAlgebraPsi (ν : I →₀ ℕ) : G.klrAlgebra m ν ≃+* (G.klrAlgebra m ν)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨(G.klrHullPsiHom m x).unop, psiHom_mem G m x.2⟩
  invFun y := ⟨(G.klrHullPsiHom m y.unop).unop, psiHom_mem G m y.unop.2⟩
  left_inv x := Subtype.ext (psiHom_psiHom G m x)
  right_inv y := MulOpposite.unop_injective (Subtype.ext (psiHom_psiHom G m y.unop))
  map_mul' x y := MulOpposite.unop_injective (Subtype.ext (by
    simp only [NonUnitalSubalgebra.coe_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_op]))
  map_add' x y := MulOpposite.unop_injective (Subtype.ext (by
    simp only [NonUnitalSubalgebra.coe_add, map_add, MulOpposite.unop_add, MulOpposite.unop_op]))

def klrAlgebraSigma (ν : I →₀ ℕ) : G.klrAlgebra m ν ≃+* G.klrAlgebra m ν where
  toFun x := ⟨G.klrHullSigmaHom m x, sigmaHom_mem G m x.2⟩
  invFun x := ⟨G.klrHullSigmaHom m x, sigmaHom_mem G m x.2⟩
  left_inv x := Subtype.ext (sigmaHom_sigmaHom G m x)
  right_inv x := Subtype.ext (sigmaHom_sigmaHom G m x)
  map_mul' x y := Subtype.ext (by simp only [NonUnitalSubalgebra.coe_mul, map_mul])
  map_add' x y := Subtype.ext (by simp only [NonUnitalSubalgebra.coe_add, map_add])

theorem klrHullPsiHom_idem (i : Fin m → I) :
    G.klrHullPsiHom m (Hull.gen _ m ∅ (.idem i)) = MulOpposite.op (Hull.gen _ m ∅ (.idem i)) := by
  rw [psiHom_gen, KLR.Flip.psiMk_idem]

theorem klrHullPsiHom_dot (a : Fin m) (i : Fin m → I) :
    G.klrHullPsiHom m (Hull.gen _ m ∅ (.dot a i)) = MulOpposite.op (Hull.gen _ m ∅ (.dot a i)) := by
  rw [psiHom_gen, KLR.Flip.psiMk_dot]

theorem klrHullPsiHom_cross (k : Fin (m - 1)) (i : Fin m → I) :
    G.klrHullPsiHom m (Hull.gen _ m ∅ (.cross k i)) =
      MulOpposite.op (Hull.gen _ m ∅ (.cross k (i ∘ sw k))) := by
  rw [psiHom_gen, KLR.Flip.psiMk_cross]

theorem klrHullSigmaHom_idem (i : Fin m → I) :
    G.klrHullSigmaHom m (Hull.gen _ m ∅ (.idem i)) = Hull.gen _ m ∅ (.idem (i ∘ Fin.rev)) := by
  rw [sigmaHom_gen, KLR.Flip.sigmaMk_idem]

theorem klrAlgebraSigma_klrAlgebraPsi (ν : I →₀ ℕ) (x : G.klrAlgebra m ν) :
    G.klrAlgebraPsi m ν (G.klrAlgebraSigma m ν x) =
      MulOpposite.op (G.klrAlgebraSigma m ν (G.klrAlgebraPsi m ν x).unop) :=
  MulOpposite.unop_injective (Subtype.ext (psiHom_sigmaHom G m x))

end SimpleGraph
