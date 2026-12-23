import Canon.RingTheory.HopfAlgebra.Pointed.Lifting.Coradical
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open Coalgebra TensorProduct

namespace CoradicalLiftingSanity

section General

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

theorem isSimpleSubcoalgebra_span_groupLike {g : C} (hg : IsGroupLikeElem k g) :
    (Submodule.span k {g}).IsSimpleSubcoalgebra := by
  have hsub : (Submodule.span k {g}).IsSubcoalgebra := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hg.comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self g) (Submodule.mem_span_singleton_self g))
  refine ⟨hsub, by simpa only [ne_eq, Submodule.span_eq_bot, Set.mem_singleton_iff, forall_eq] using
    hg.ne_zero, fun E hE _ => ?_⟩
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hE hxE)
    have hc : c ≠ 0 := by rintro rfl; simp only [zero_smul, ne_eq, not_true_eq_false] at hx0
    exact le_antisymm hE ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((Submodule.smul_mem_iff E hc).mp hxE))

/-- A group-like element lies in the coradical. -/
theorem mem_coradical_of_isGroupLike {g : C} (hg : IsGroupLikeElem k g) : g ∈ coradical k C :=
  le_iSup₂ (f := fun (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra) => D) _
    (isSimpleSubcoalgebra_span_groupLike hg) (Submodule.mem_span_singleton_self g)

/-- `k G(C) ⊆ C₀`. -/
theorem span_groupLike_le_coradical :
    Submodule.span k {g : C | IsGroupLikeElem k g} ≤ coradical k C :=
  Submodule.span_le.mpr fun _ hg => mem_coradical_of_isGroupLike hg

/-- A simple subcoalgebra containing a group-like `g` is the line `k g`. -/
theorem eq_span_of_isSimpleSubcoalgebra {E : Submodule k C} (hE : E.IsSimpleSubcoalgebra)
    {g : C} (hg : IsGroupLikeElem k g) (hgE : g ∈ E) : E = Submodule.span k {g} := by
  have hle : Submodule.span k {g} ≤ E := (Submodule.span_singleton_le_iff_mem _ _).mpr hgE
  rcases hE.eq_bot_or_eq _ hle (isSimpleSubcoalgebra_span_groupLike hg).isSubcoalgebra with h | h
  · exact absurd h (isSimpleSubcoalgebra_span_groupLike hg).ne_bot
  · exact h.symm

/-- A group-like element lies in `C₁`. -/
theorem mem_coradicalFiltration_one_of_isGroupLike {g : C} (hg : IsGroupLikeElem k g) :
    g ∈ coradicalFiltration k C 1 := by
  refine Submodule.mem_comap.mpr (Submodule.mem_sup_left ?_)
  rw [hg.comul_eq_tmul_self]
  exact Submodule.apply_mem_map₂ _ (mem_coradical_of_isGroupLike hg) Submodule.mem_top

/-- A `(g, h)`-skew-primitive element (`Δx = g ⊗ x + x ⊗ h`, `g, h` group-like) lies in `C₁`. -/
theorem mem_coradicalFiltration_one_of_skewPrimitive {g h x : C} (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h) (hx : comul (R := k) x = g ⊗ₜ x + x ⊗ₜ h) :
    x ∈ coradicalFiltration k C 1 := by
  refine Submodule.mem_comap.mpr ?_
  rw [hx]
  exact Submodule.add_mem _ (Submodule.mem_sup_left
    (Submodule.apply_mem_map₂ _ (mem_coradical_of_isGroupLike hg) Submodule.mem_top))
    (Submodule.mem_sup_right
      (Submodule.apply_mem_map₂ _ Submodule.mem_top (mem_coradical_of_isGroupLike hh)))

/-- `C_n = C` forces `C_{n+1} = C`. -/
theorem coradicalFiltration_succ_eq_top {n : ℕ} (h : coradicalFiltration k C n = ⊤) :
    coradicalFiltration k C (n + 1) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => Submodule.mem_comap.mpr (Submodule.mem_sup_left ?_)
  change comul (R := k) x ∈ Submodule.map₂ (TensorProduct.mk k C C) (coradicalFiltration k C n) ⊤
  rw [h, TensorProduct.map₂_mk_top_top_eq_top]
  exact Submodule.mem_top

theorem coradical_eq_top_of_span (h : Submodule.span k {g : C | IsGroupLikeElem k g} = ⊤) :
    coradical k C = ⊤ := by
  refine top_le_iff.mp (h ▸ Submodule.span_le.mpr fun g hg => ?_)
  have h' : Submodule.span k {g} ≤ coradical k C :=
    le_iSup₂ (f := fun (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra) => D) _
      (isSimpleSubcoalgebra_span_groupLike hg)
  exact h' (Submodule.mem_span_singleton_self g)

theorem coradicalFiltration_eq_top_of_span
    (h : Submodule.span k {g : C | IsGroupLikeElem k g} = ⊤) (n : ℕ) :
    coradicalFiltration k C n = ⊤ := by
  cases n with
  | zero => exact coradical_eq_top_of_span h
  | succ n =>
    refine eq_top_iff.mpr fun x _ => Submodule.mem_comap.mpr (Submodule.mem_sup_right ?_)
    rw [coradical_eq_top_of_span h, TensorProduct.map₂_mk_top_top_eq_top]
    exact Submodule.mem_top

/-- The degree-`(-1)` part of the filtration of `C ⊗ C` is `0`. -/
theorem eq_zero_of_mem_lower_zero {x : C ⊗[k] C}
    (hx : x ∈ ⨆ (pq : ℕ × ℕ) (_ : pq.1 + pq.2 + 1 = 0), Submodule.map₂ (TensorProduct.mk k C C)
      (coradicalFiltration k C pq.1) (coradicalFiltration k C pq.2)) : x = 0 := by
  simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, iSup_neg,
    iSup_bot, Submodule.mem_bot] using hx

end General

/-- `ℚ[ℤ/2]`. -/
abbrev A2 := AddMonoidAlgebra ℚ (ZMod 2)

/-- The generator `T` of `ℚ[ℤ/2]`. -/
abbrev gen : A2 := AddMonoidAlgebra.single 1 1

/-- The trivial grading of `ℚ[ℤ/2]`: everything in degree `0`. -/
abbrev triv : ℕ → Submodule ℚ A2 :=
  AddMonoidAlgebra.gradeBy ℚ ⇑(0 : ZMod 2 →+ ℕ)

theorem triv_zero : triv 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ => rfl

theorem triv_eq_zero {n : ℕ} (hn : n ≠ 0) {a : A2} (ha : a ∈ triv n) : a = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  by_contra hm
  exact hn (ha m (Finsupp.mem_support_iff.mpr hm)).symm

instance triv.gradedBialgebra : GradedBialgebra triv :=
  { (inferInstance : GradedAlgebra triv) with
    comul_mem := fun n a ha => by
      by_cases hn : n = 0
      · subst hn
        refine Submodule.mem_iSup_of_mem ((0, 0) : ℕ × ℕ) (Submodule.mem_iSup_of_mem rfl ?_)
        rw [triv_zero, TensorProduct.map₂_mk_top_top_eq_top]
        exact Submodule.mem_top
      · rw [triv_eq_zero hn ha, map_zero]; exact Submodule.zero_mem _
    counit_eq_zero := fun i hi a ha => by rw [triv_eq_zero hi ha, map_zero] }

theorem span_groupLike_A2 : Submodule.span ℚ {g : A2 | IsGroupLikeElem ℚ g} = ⊤ :=
  AddMonoidAlgebra.span_isGroupLikeElem (R := ℚ) (A := ℚ)

theorem coradicalFiltration_A2 (n : ℕ) : coradicalFiltration ℚ A2 n = ⊤ :=
  coradicalFiltration_eq_top_of_span span_groupLike_A2 n

theorem isPointed_A2 : HopfAlgebra.IsPointed ℚ A2 := by
  change coradical ℚ A2 = _
  rw [coradical_eq_top_of_span span_groupLike_A2, span_groupLike_A2]

theorem comap_pred_zero :
    (coradicalFiltrationPred ℚ A2 0).comap (coradicalFiltration ℚ A2 0).subtype = ⊥ := by
  simp only [coradicalFiltrationPred, Submodule.comap_bot, Submodule.ker_subtype]

instance (n : ℕ) : Subsingleton (AssociatedGradedPiece ℚ A2 (n + 1)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | H x => ?_
  induction b using Submodule.Quotient.induction_on with | H y => ?_
  rw [Submodule.Quotient.eq]
  simp only [coradicalFiltrationPred, coradicalFiltration_A2 n, Submodule.comap_top,
    Submodule.mem_top]

instance (n : ℕ) : Subsingleton (triv (n + 1)) :=
  ⟨fun a b => Subtype.ext ((triv_eq_zero n.succ_ne_zero a.2).trans
    (triv_eq_zero n.succ_ne_zero b.2).symm)⟩

theorem gen_mul_gen : gen * gen = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, mul_one]
  rfl

/-- The identification `A(0) = A ≃ A = C₀ = gr A(0)` through a linear automorphism `φ` of `A`
(and `0` in positive degrees). -/
def gradedEquiv (φ : A2 ≃ₗ[ℚ] A2) : ∀ n, triv n ≃ₗ[ℚ] AssociatedGradedPiece ℚ A2 n
  | 0 => (LinearEquiv.ofEq _ _ triv_zero).trans (Submodule.topEquiv.trans (φ.trans
      (Submodule.topEquiv.symm.trans ((LinearEquiv.ofEq _ _ (coradicalFiltration_A2 0).symm).trans
        (Submodule.quotEquivOfEqBot _ comap_pred_zero).symm))))
  | _ + 1 => LinearEquiv.ofSubsingleton _ _

theorem gradedEquiv_zero (φ : A2 ≃ₗ[ℚ] A2) (c : triv 0) : gradedEquiv φ 0 c =
    Submodule.Quotient.mk ⟨φ c, by rw [coradicalFiltration_A2]; exact Submodule.mem_top⟩ :=
  rfl

/-- Sweedler's four-dimensional Hopf algebra over `ℚ`: `u = a·1 + b·g + c·x + d·gx`, with
`g² = 1`, `x² = 0`, `xg = -gx`, `Δg = g ⊗ g`, `Δx = x ⊗ 1 + g ⊗ x`. -/
@[ext] structure Sw where
  /-- The coefficient of `1`. -/
  a : ℚ
  /-- The coefficient of `g`. -/
  b : ℚ
  /-- The coefficient of `x`. -/
  c : ℚ
  /-- The coefficient of `gx`. -/
  d : ℚ

namespace Sw

/-- The coordinates `(a, b, c, d)`. -/
def equivProd : Sw ≃ ℚ × ℚ × ℚ × ℚ where
  toFun u := (u.a, u.b, u.c, u.d)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup Sw := equivProd.addCommGroup

instance : Module ℚ Sw := equivProd.module ℚ

theorem zero_def : (0 : Sw) = ⟨0, 0, 0, 0⟩ := rfl

theorem add_def (u v : Sw) : u + v = ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩ := rfl

theorem neg_def (u : Sw) : -u = ⟨-u.a, -u.b, -u.c, -u.d⟩ := rfl

theorem sub_def (u v : Sw) : u - v = ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d⟩ := rfl

theorem smul_def (r : ℚ) (u : Sw) : r • u = ⟨r * u.a, r * u.b, r * u.c, r * u.d⟩ := rfl

instance : Mul Sw :=
  ⟨fun u v => ⟨u.a * v.a + u.b * v.b, u.a * v.b + u.b * v.a,
    u.a * v.c + u.c * v.a + u.b * v.d - u.d * v.b, u.a * v.d + u.d * v.a + u.b * v.c - u.c * v.b⟩⟩

instance : One Sw := ⟨⟨1, 0, 0, 0⟩⟩

theorem mul_def (u v : Sw) : u * v = ⟨u.a * v.a + u.b * v.b, u.a * v.b + u.b * v.a,
    u.a * v.c + u.c * v.a + u.b * v.d - u.d * v.b,
    u.a * v.d + u.d * v.a + u.b * v.c - u.c * v.b⟩ := rfl

theorem one_def : (1 : Sw) = ⟨1, 0, 0, 0⟩ := rfl

instance : Ring Sw :=
  { (inferInstance : AddCommGroup Sw) with
    mul_assoc := fun u v w => by ext <;> simp only [mul_def] <;> ring
    one_mul := fun u => by ext <;> simp only [mul_def, one_def] <;> ring
    mul_one := fun u => by ext <;> simp only [mul_def, one_def] <;> ring
    left_distrib := fun u v w => by ext <;> simp only [mul_def, add_def] <;> ring
    right_distrib := fun u v w => by ext <;> simp only [mul_def, add_def] <;> ring
    zero_mul := fun u => by ext <;> simp only [mul_def, zero_def] <;> ring
    mul_zero := fun u => by ext <;> simp only [mul_def, zero_def] <;> ring }

instance : Algebra ℚ Sw :=
  Algebra.ofModule (fun r u v => by ext <;> simp only [mul_def, smul_def] <;> ring)
    (fun r u v => by ext <;> simp only [mul_def, smul_def] <;> ring)

/-- `g`. -/
def G : Sw := ⟨0, 1, 0, 0⟩

/-- `x`. -/
def X : Sw := ⟨0, 0, 1, 0⟩

/-- `gx`. -/
def GX : Sw := ⟨0, 0, 0, 1⟩

theorem eq_basis (u : Sw) : u = u.a • (1 : Sw) + u.b • G + u.c • X + u.d • GX := by
  ext <;> simp only [add_def, smul_def, one_def, G, X, GX] <;> ring

theorem G_mul_G : G * G = 1 := by ext <;> simp only [mul_def, one_def, G] <;> ring
theorem G_mul_X : G * X = GX := by ext <;> simp only [mul_def, G, X, GX] <;> ring
theorem G_mul_GX : G * GX = X := by ext <;> simp only [mul_def, G, X, GX] <;> ring
theorem X_mul_G : X * G = -GX := by ext <;> simp only [mul_def, neg_def, G, X, GX] <;> ring
theorem X_mul_X : X * X = 0 := by ext <;> simp only [mul_def, zero_def, X] <;> ring
theorem X_mul_GX : X * GX = 0 := by ext <;> simp only [mul_def, zero_def, X, GX] <;> ring
theorem GX_mul_G : GX * G = -X := by ext <;> simp only [mul_def, neg_def, G, X, GX] <;> ring
theorem GX_mul_X : GX * X = 0 := by ext <;> simp only [mul_def, zero_def, X, GX] <;> ring
theorem GX_mul_GX : GX * GX = 0 := by ext <;> simp only [mul_def, zero_def, GX] <;> ring

theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : Sw →ₗ[ℚ] M}
    (h1 : f 1 = g 1) (hG : f G = g G) (hX : f X = g X) (hGX : f GX = g GX) : f = g :=
  LinearMap.ext fun u => by rw [eq_basis u]; simp only [map_add, map_smul, h1, hG, hX, hGX]

/-- The tensor `a·(1 ⊗ 1) + b·(g ⊗ g) + c·(x ⊗ 1 + g ⊗ x) + d·(gx ⊗ g + 1 ⊗ gx)`. -/
def comulExpr (a b c d : ℚ) : Sw ⊗[ℚ] Sw :=
  a • ((1 : Sw) ⊗ₜ (1 : Sw)) + b • (G ⊗ₜ G) + c • (X ⊗ₜ 1 + G ⊗ₜ X) + d • (GX ⊗ₜ G + 1 ⊗ₜ GX)

/-- `Δ`, on the basis: `Δ1 = 1 ⊗ 1`, `Δg = g ⊗ g`, `Δx = x ⊗ 1 + g ⊗ x`,
`Δ(gx) = gx ⊗ g + 1 ⊗ gx`. -/
def comulMap : Sw →ₗ[ℚ] Sw ⊗[ℚ] Sw where
  toFun u := comulExpr u.a u.b u.c u.d
  map_add' u v := by simp only [comulExpr, add_def, add_smul]; abel
  map_smul' r u := by simp only [comulExpr, smul_def, mul_smul, smul_add, RingHom.id_apply]

/-- `ε(a·1 + b·g + c·x + d·gx) = a + b`. -/
def counitMap : Sw →ₗ[ℚ] ℚ where
  toFun u := u.a + u.b
  map_add' u v := by simp only [add_def]; ring
  map_smul' r u := by simp only [smul_def, smul_eq_mul, RingHom.id_apply]; ring

theorem comulMap_one : comulMap 1 = (1 : Sw) ⊗ₜ (1 : Sw) := by
  change comulExpr 1 0 0 0 = _
  simp only [comulExpr, one_smul, zero_smul, add_zero]
theorem comulMap_G : comulMap G = G ⊗ₜ G := by
  change comulExpr 0 1 0 0 = _
  simp only [comulExpr, one_smul, zero_smul, add_zero, zero_add]
theorem comulMap_X : comulMap X = X ⊗ₜ 1 + G ⊗ₜ X := by
  change comulExpr 0 0 1 0 = _
  simp only [comulExpr, one_smul, zero_smul, add_zero, zero_add]
theorem comulMap_GX : comulMap GX = GX ⊗ₜ G + 1 ⊗ₜ GX := by
  change comulExpr 0 0 0 1 = _
  simp only [comulExpr, one_smul, zero_smul, zero_add]

theorem counitMap_one : counitMap 1 = 1 := by change (1 : ℚ) + 0 = 1; ring
theorem counitMap_G : counitMap G = 1 := by change (0 : ℚ) + 1 = 1; ring
theorem counitMap_X : counitMap X = 0 := by change (0 : ℚ) + 0 = 0; ring
theorem counitMap_GX : counitMap GX = 0 := by change (0 : ℚ) + 0 = 0; ring

instance : Coalgebra ℚ Sw where
  comul := comulMap
  counit := counitMap
  coassoc := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulMap_one, comulMap_G, comulMap_X,
        comulMap_GX, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.assoc_tmul, add_tmul, tmul_add] <;> abel
  rTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;>
      simp only [LinearMap.comp_apply, comulMap_one, comulMap_G, comulMap_X, comulMap_GX, map_add,
        LinearMap.rTensor_tmul, counitMap_one, counitMap_G, counitMap_X, counitMap_GX,
        TensorProduct.mk_apply, zero_tmul, zero_add]
  lTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;>
      simp only [LinearMap.comp_apply, comulMap_one, comulMap_G, comulMap_X, comulMap_GX, map_add,
        LinearMap.lTensor_tmul, counitMap_one, counitMap_G, counitMap_X, counitMap_GX,
        LinearMap.flip_apply, TensorProduct.mk_apply, tmul_zero, add_zero]

theorem comul_apply (u : Sw) : comul (R := ℚ) u = comulExpr u.a u.b u.c u.d := rfl

theorem comul_one' : comul (R := ℚ) (1 : Sw) = (1 : Sw) ⊗ₜ (1 : Sw) := comulMap_one
theorem comul_G : comul (R := ℚ) G = G ⊗ₜ G := comulMap_G
theorem comul_X : comul (R := ℚ) X = X ⊗ₜ 1 + G ⊗ₜ X := comulMap_X
theorem comul_GX : comul (R := ℚ) GX = GX ⊗ₜ G + 1 ⊗ₜ GX := comulMap_GX

theorem counit_apply (u : Sw) : counit (R := ℚ) u = u.a + u.b := rfl

theorem comul_mul_bilin : (LinearMap.mul ℚ Sw).compr₂ (comul (R := ℚ)) =
    (LinearMap.mul ℚ (Sw ⊗[ℚ] Sw)).compl₁₂ (comul (R := ℚ)) (comul (R := ℚ)) := by
  refine linearMap_ext ?_ ?_ ?_ ?_ <;> refine linearMap_ext ?_ ?_ ?_ ?_ <;>
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', one_mul,
      mul_one, G_mul_G, G_mul_X, G_mul_GX, X_mul_G, X_mul_X, X_mul_GX, GX_mul_G, GX_mul_X,
      GX_mul_GX, map_neg, map_zero, comul_one', comul_G, comul_X, comul_GX, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, neg_tmul, tmul_neg, zero_tmul, tmul_zero] <;> abel

theorem counit_one' : counit (R := ℚ) (1 : Sw) = 1 := counitMap_one
theorem counit_G : counit (R := ℚ) G = 1 := counitMap_G
theorem counit_X : counit (R := ℚ) X = 0 := counitMap_X
theorem counit_GX : counit (R := ℚ) GX = 0 := counitMap_GX

instance : Bialgebra ℚ Sw :=
  Bialgebra.mk' ℚ Sw counit_one'
    (fun {u v} => by simp only [counit_apply, mul_def]; ring)
    comul_one' (fun {u v} => LinearMap.congr_fun₂ comul_mul_bilin u v)

/-- The antipode `S(1) = 1`, `S(g) = g`, `S(x) = -gx`, `S(gx) = x`. -/
def antipodeMap : Sw →ₗ[ℚ] Sw where
  toFun u := ⟨u.a, u.b, u.d, -u.c⟩
  map_add' u v := by ext <;> simp only [add_def] <;> ring
  map_smul' r u := by ext <;> simp only [smul_def, RingHom.id_apply] <;> ring

theorem antipodeMap_one : antipodeMap 1 = 1 := by
  ext <;> simp only [antipodeMap, LinearMap.coe_mk, AddHom.coe_mk, one_def] <;> ring
theorem antipodeMap_G : antipodeMap G = G := by
  ext <;> simp only [antipodeMap, LinearMap.coe_mk, AddHom.coe_mk, G] <;> ring
theorem antipodeMap_X : antipodeMap X = -GX := by
  ext <;> simp only [antipodeMap, LinearMap.coe_mk, AddHom.coe_mk, X, GX, neg_def] <;> ring
theorem antipodeMap_GX : antipodeMap GX = X := by
  ext <;> simp only [antipodeMap, LinearMap.coe_mk, AddHom.coe_mk, X, GX] <;> ring

instance : HopfAlgebra ℚ Sw :=
  { (inferInstance : Bialgebra ℚ Sw) with
    antipode := antipodeMap
    mul_antipode_rTensor_comul := by
      refine linearMap_ext ?_ ?_ ?_ ?_ <;>
        simp only [LinearMap.comp_apply, comul_one', comul_G, comul_X, comul_GX, map_add,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeMap_one, antipodeMap_G,
          antipodeMap_X, antipodeMap_GX, Algebra.linearMap_apply, counit_one', counit_G,
          counit_X, counit_GX, map_one, map_zero, one_mul, mul_one, G_mul_G, G_mul_X,
          X_mul_G] <;> abel
    mul_antipode_lTensor_comul := by
      refine linearMap_ext ?_ ?_ ?_ ?_ <;>
        simp only [LinearMap.comp_apply, comul_one', comul_G, comul_X, comul_GX, map_add,
          LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeMap_one, antipodeMap_G,
          antipodeMap_X, antipodeMap_GX, Algebra.linearMap_apply, counit_one', counit_G,
          counit_X, counit_GX, map_one, map_zero, one_mul, mul_one, mul_neg, G_mul_G,
          G_mul_GX, GX_mul_G] <;> abel }

end Sw

namespace Sw

theorem one_c : (1 : Sw).c = 0 := rfl
theorem one_d : (1 : Sw).d = 0 := rfl
theorem G_c : G.c = 0 := rfl
theorem G_d : G.d = 0 := rfl
theorem X_c : X.c = 1 := rfl
theorem X_d : X.d = 0 := rfl
theorem GX_c : GX.c = 0 := rfl
theorem GX_d : GX.d = 1 := rfl

theorem isGroupLike_one : IsGroupLikeElem ℚ (1 : Sw) := ⟨counit_one', comul_one'⟩

theorem isGroupLike_G : IsGroupLikeElem ℚ G := ⟨counit_G, comul_G⟩

/-- The degree-`0` span `ℚ·1 ⊕ ℚ·g`. -/
def S0 : Submodule ℚ Sw where
  carrier := {u | u.c = 0 ∧ u.d = 0}
  add_mem' {u v} hu hv := ⟨show u.c + v.c = 0 by rw [hu.1, hv.1, add_zero],
    show u.d + v.d = 0 by rw [hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {u} hu := ⟨show r * u.c = 0 by rw [hu.1, mul_zero],
    show r * u.d = 0 by rw [hu.2, mul_zero]⟩

/-- The degree-`1` span `ℚ·x ⊕ ℚ·gx`. -/
def S1 : Submodule ℚ Sw where
  carrier := {u | u.a = 0 ∧ u.b = 0}
  add_mem' {u v} hu hv := ⟨show u.a + v.a = 0 by rw [hu.1, hv.1, add_zero],
    show u.b + v.b = 0 by rw [hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {u} hu := ⟨show r * u.a = 0 by rw [hu.1, mul_zero],
    show r * u.b = 0 by rw [hu.2, mul_zero]⟩

theorem mem_S0_iff {u : Sw} : u ∈ S0 ↔ u.c = 0 ∧ u.d = 0 := Iff.rfl

theorem mem_S1_iff {u : Sw} : u ∈ S1 ↔ u.a = 0 ∧ u.b = 0 := Iff.rfl

theorem one_mem_S0 : (1 : Sw) ∈ S0 := ⟨rfl, rfl⟩
theorem G_mem_S0 : G ∈ S0 := ⟨rfl, rfl⟩
theorem X_mem_S1 : X ∈ S1 := ⟨rfl, rfl⟩
theorem GX_mem_S1 : GX ∈ S1 := ⟨rfl, rfl⟩

theorem eq_of_mem_S0 {u : Sw} (hu : u ∈ S0) : u = u.a • (1 : Sw) + u.b • G := by
  have h := eq_basis u
  rw [hu.1, hu.2, zero_smul, zero_smul, add_zero, add_zero] at h
  exact h

theorem eq_of_mem_S1 {u : Sw} (hu : u ∈ S1) : u = u.c • X + u.d • GX := by
  have h := eq_basis u
  rw [hu.1, hu.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

/-- The coordinate `c`. -/
def coordC : Sw →ₗ[ℚ] ℚ where
  toFun u := u.c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate `d`. -/
def coordD : Sw →ₗ[ℚ] ℚ where
  toFun u := u.d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `y ⊗ z ↦ z.c • y`. -/
def extractC : Sw ⊗[ℚ] Sw →ₗ[ℚ] Sw :=
  (TensorProduct.rid ℚ Sw).toLinearMap ∘ₗ coordC.lTensor Sw

/-- `y ⊗ z ↦ z.d • y`. -/
def extractD : Sw ⊗[ℚ] Sw →ₗ[ℚ] Sw :=
  (TensorProduct.rid ℚ Sw).toLinearMap ∘ₗ coordD.lTensor Sw

theorem extractC_tmul (y z : Sw) : extractC (y ⊗ₜ z) = z.c • y := by
  simp only [extractC, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

theorem extractD_tmul (y z : Sw) : extractD (y ⊗ₜ z) = z.d • y := by
  simp only [extractD, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

theorem extractC_comul (u : Sw) : extractC (comul (R := ℚ) u) = u.c • G := by
  rw [comul_apply]
  simp only [comulExpr, map_add, map_smul, extractC_tmul, one_c, G_c, X_c, GX_c, zero_smul,
    one_smul, smul_zero, add_zero, zero_add]

theorem extractD_comul (u : Sw) : extractD (comul (R := ℚ) u) = u.d • (1 : Sw) := by
  rw [comul_apply]
  simp only [comulExpr, map_add, map_smul, extractD_tmul, one_d, G_d, X_d, GX_d, zero_smul,
    one_smul, smul_zero, add_zero, zero_add]

theorem extract_mem {E : Submodule ℚ Sw} (hE : E.IsSubcoalgebra) {f : Sw ⊗[ℚ] Sw →ₗ[ℚ] Sw}
    (hf : ∀ y z, ∃ r : ℚ, f (y ⊗ₜ z) = r • y) {u : Sw} (hu : u ∈ E) :
    f (comul (R := ℚ) u) ∈ E := by
  have h : Submodule.map₂ (TensorProduct.mk ℚ Sw Sw) E E ≤ E.comap f :=
    Submodule.map₂_le.mpr fun y hy z _ => by
      obtain ⟨r, hr⟩ := hf y z
      rw [TensorProduct.mk_apply, Submodule.mem_comap, hr]
      exact E.smul_mem r hy
  exact h (hE u hu)

/-- The coradical of Sweedler's algebra is `ℚ·1 ⊕ ℚ·g`. -/
theorem coradical_eq : coradical ℚ Sw = S0 := by
  refine le_antisymm ?_ fun u hu => ?_
  · unfold coradical
    refine iSup₂_le fun E hE u hu => ⟨?_, ?_⟩
    · by_contra hc
      have h := extract_mem hE.isSubcoalgebra (fun y z => ⟨z.c, extractC_tmul y z⟩) hu
      rw [extractC_comul] at h
      have hu' := eq_span_of_isSimpleSubcoalgebra hE isGroupLike_G
        ((Submodule.smul_mem_iff E hc).mp h) ▸ hu
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu'
      exact hc (by rw [← hr]; exact mul_zero r)
    · by_contra hc
      have h := extract_mem hE.isSubcoalgebra (fun y z => ⟨z.d, extractD_tmul y z⟩) hu
      rw [extractD_comul] at h
      have hu' := eq_span_of_isSimpleSubcoalgebra hE isGroupLike_one
        ((Submodule.smul_mem_iff E hc).mp h) ▸ hu
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu'
      exact hc (by rw [← hr]; exact mul_zero r)
  · rw [eq_of_mem_S0 hu]
    exact add_mem (Submodule.smul_mem _ _ (mem_coradical_of_isGroupLike isGroupLike_one))
      (Submodule.smul_mem _ _ (mem_coradical_of_isGroupLike isGroupLike_G))

theorem coradicalFiltration_zero : coradicalFiltration ℚ Sw 0 = S0 := coradical_eq

/-- Sweedler's algebra is pointed. -/
theorem isPointed : HopfAlgebra.IsPointed ℚ Sw := by
  change coradical ℚ Sw = Submodule.span ℚ {g : Sw | IsGroupLikeElem ℚ g}
  refine le_antisymm (fun u hu => ?_) span_groupLike_le_coradical
  rw [coradical_eq] at hu
  rw [eq_of_mem_S0 hu]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span isGroupLike_one))
    (Submodule.smul_mem _ _ (Submodule.subset_span isGroupLike_G))

theorem coradicalFiltration_one : coradicalFiltration ℚ Sw 1 = ⊤ := by
  refine eq_top_iff.mpr fun u _ => ?_
  rw [eq_basis u]
  have h1 := mem_coradicalFiltration_one_of_isGroupLike isGroupLike_one
  have hG := mem_coradicalFiltration_one_of_isGroupLike isGroupLike_G
  have hX := mem_coradicalFiltration_one_of_skewPrimitive isGroupLike_G isGroupLike_one
    (by rw [comul_X, add_comm])
  have hGX := mem_coradicalFiltration_one_of_skewPrimitive isGroupLike_one isGroupLike_G
    (by rw [comul_GX, add_comm])
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hG))
    (Submodule.smul_mem _ _ hX)) (Submodule.smul_mem _ _ hGX)

theorem coradicalFiltration_succ (n : ℕ) : coradicalFiltration ℚ Sw (n + 1) = ⊤ := by
  induction n with
  | zero => exact coradicalFiltration_one
  | succ n ih => exact coradicalFiltration_succ_eq_top ih

/-- The grading with `1, g` in degree `0` and `x, gx` in degree `m`. -/
def grading (m n : ℕ) : Submodule ℚ Sw :=
  if n = 0 then S0 else if n = m then S1 else ⊥

theorem grading_zero (m : ℕ) : grading m 0 = S0 := if_pos rfl

theorem grading_self {m : ℕ} (hm : m ≠ 0) : grading m m = S1 := by
  rw [grading, if_neg hm, if_pos rfl]

theorem grading_other {m n : ℕ} (h0 : n ≠ 0) (hm : n ≠ m) : grading m n = ⊥ := by
  rw [grading, if_neg h0, if_neg hm]

theorem mem_grading_cases {m i : ℕ} [NeZero m] {u : Sw} (hu : u ∈ grading m i) :
    (i = 0 ∧ u ∈ S0) ∨ (i = m ∧ u ∈ S1) ∨ u = 0 := by
  by_cases h0 : i = 0
  · subst h0
    exact Or.inl ⟨rfl, grading_zero m ▸ hu⟩
  · by_cases hm : i = m
    · subst hm
      exact Or.inr (Or.inl ⟨rfl, grading_self h0 ▸ hu⟩)
    · exact Or.inr (Or.inr ((Submodule.mem_bot ℚ).mp (grading_other h0 hm ▸ hu)))

/-- The degree-`0` part `a·1 + b·g`. -/
def proj0 : Sw →ₗ[ℚ] Sw where
  toFun u := ⟨u.a, u.b, 0, 0⟩
  map_add' u v := by ext <;> simp only [add_def] <;> ring
  map_smul' r u := by ext <;> simp only [smul_def, RingHom.id_apply] <;> ring

/-- The degree-`m` part `c·x + d·gx`. -/
def proj1 : Sw →ₗ[ℚ] Sw where
  toFun u := ⟨0, 0, u.c, u.d⟩
  map_add' u v := by ext <;> simp only [add_def] <;> ring
  map_smul' r u := by ext <;> simp only [smul_def, RingHom.id_apply] <;> ring

theorem proj0_mem (m : ℕ) (u : Sw) : proj0 u ∈ grading m 0 := by
  rw [grading_zero]; exact ⟨rfl, rfl⟩

theorem proj1_mem (m : ℕ) [NeZero m] (u : Sw) : proj1 u ∈ grading m m := by
  rw [grading_self (NeZero.ne m)]; exact ⟨rfl, rfl⟩

/-- The decomposition `u = (a·1 + b·g) + (c·x + d·gx)`. -/
def decomp (m : ℕ) [NeZero m] : Sw →ₗ[ℚ] DirectSum ℕ (fun n => grading m n) :=
  DirectSum.lof ℚ ℕ (fun n => grading m n) 0 ∘ₗ proj0.codRestrict _ (proj0_mem m) +
    DirectSum.lof ℚ ℕ (fun n => grading m n) m ∘ₗ proj1.codRestrict _ (proj1_mem m)

theorem decomp_apply (m : ℕ) [NeZero m] (u : Sw) : decomp m u =
    DirectSum.of (fun n => grading m n) 0 ⟨proj0 u, proj0_mem m u⟩ +
      DirectSum.of (fun n => grading m n) m ⟨proj1 u, proj1_mem m u⟩ := rfl

instance decomposition (m : ℕ) [NeZero m] : DirectSum.Decomposition (grading m) where
  decompose' := decomp m
  left_inv u := by
    rw [decomp_apply, map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    ext <;> simp only [proj0, proj1, LinearMap.coe_mk, AddHom.coe_mk, add_def] <;> ring
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of, decomp_apply]
      rcases mem_grading_cases y.2 with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | hy
      · have e0 : (⟨proj0 y, proj0_mem m y⟩ : grading m 0) = y :=
          Subtype.ext (Sw.ext rfl rfl hy.1.symm hy.2.symm)
        have e1 : (⟨proj1 y, proj1_mem m y⟩ : grading m m) = 0 :=
          Subtype.ext (Sw.ext rfl rfl hy.1 hy.2)
        rw [e0, e1, map_zero, add_zero]
      · have e0 : (⟨proj0 y, proj0_mem i y⟩ : grading i 0) = 0 :=
          Subtype.ext (Sw.ext hy.1 hy.2 rfl rfl)
        have e1 : (⟨proj1 y, proj1_mem i y⟩ : grading i i) = y :=
          Subtype.ext (Sw.ext hy.1.symm hy.2.symm rfl rfl)
        rw [e0, e1, map_zero, zero_add]
      · obtain rfl : y = 0 := Subtype.ext hy
        have e0 : (⟨proj0 ((0 : grading m i) : Sw), proj0_mem m _⟩ : grading m 0) = 0 :=
          Subtype.ext (Sw.ext rfl rfl rfl rfl)
        have e1 : (⟨proj1 ((0 : grading m i) : Sw), proj1_mem m _⟩ : grading m m) = 0 :=
          Subtype.ext (Sw.ext rfl rfl rfl rfl)
        rw [e0, e1, map_zero, map_zero, map_zero, add_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem tmul_mem_antidiagonal {m i j n : ℕ} (h : i + j = n) {y z : Sw} (hy : y ∈ grading m i)
    (hz : z ∈ grading m j) : y ⊗ₜ z ∈ Submodule.tensorAntidiagonal (grading m) n :=
  Submodule.mem_iSup_of_mem ((i, j) : ℕ × ℕ)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ hy hz))

theorem comul_mem_grading (m : ℕ) [NeZero m] (n : ℕ) (u : Sw) (hu : u ∈ grading m n) :
    comul (R := ℚ) u ∈ Submodule.tensorAntidiagonal (grading m) n := by
  have h1 : (1 : Sw) ∈ grading m 0 := by rw [grading_zero]; exact one_mem_S0
  have hG : G ∈ grading m 0 := by rw [grading_zero]; exact G_mem_S0
  have hX : X ∈ grading m m := by rw [grading_self (NeZero.ne m)]; exact X_mem_S1
  have hGX : GX ∈ grading m m := by rw [grading_self (NeZero.ne m)]; exact GX_mem_S1
  rcases mem_grading_cases hu with ⟨rfl, hu0⟩ | ⟨rfl, hu0⟩ | rfl
  · rw [eq_of_mem_S0 hu0, map_add, map_smul, map_smul, comul_one', comul_G]
    exact add_mem (Submodule.smul_mem _ _ (tmul_mem_antidiagonal (add_zero 0) h1 h1))
      (Submodule.smul_mem _ _ (tmul_mem_antidiagonal (add_zero 0) hG hG))
  · rw [eq_of_mem_S1 hu0, map_add, map_smul, map_smul, comul_X, comul_GX]
    exact add_mem (Submodule.smul_mem _ _ (add_mem (tmul_mem_antidiagonal (add_zero _) hX h1)
        (tmul_mem_antidiagonal (zero_add _) hG hX)))
      (Submodule.smul_mem _ _ (add_mem (tmul_mem_antidiagonal (add_zero _) hGX hG)
        (tmul_mem_antidiagonal (zero_add _) h1 hGX)))
  · rw [map_zero]; exact zero_mem _

theorem counit_eq_zero_grading (m : ℕ) [NeZero m] (i : ℕ) (hi : i ≠ 0) (u : Sw)
    (hu : u ∈ grading m i) : counit (R := ℚ) u = 0 := by
  rcases mem_grading_cases hu with ⟨rfl, -⟩ | ⟨rfl, hu0⟩ | rfl
  · exact absurd rfl hi
  · rw [counit_apply, hu0.1, hu0.2, add_zero]
  · rw [map_zero]

instance gradedCoalgebra (m : ℕ) [NeZero m] : GradedCoalgebra (grading m) where
  comul_mem := comul_mem_grading m
  counit_eq_zero := counit_eq_zero_grading m

instance gradedBialgebra : GradedBialgebra (grading 1) :=
  { (inferInstance : GradedCoalgebra (grading 1)) with
    one_mem := grading_zero 1 ▸ one_mem_S0
    mul_mem := fun i j u v hu hv => by
      rcases mem_grading_cases hu with ⟨rfl, hu0⟩ | ⟨rfl, hu0⟩ | rfl
      · rcases mem_grading_cases hv with ⟨rfl, hv0⟩ | ⟨rfl, hv0⟩ | rfl
        · show u * v ∈ grading 1 0
          rw [grading_zero]
          refine mem_S0_iff.mpr ⟨?_, ?_⟩ <;>
            simp only [mul_def, hu0.1, hu0.2, hv0.1, hv0.2] <;> ring
        · show u * v ∈ grading 1 1
          rw [grading_self one_ne_zero]
          refine mem_S1_iff.mpr ⟨?_, ?_⟩ <;>
            simp only [mul_def, hu0.1, hu0.2, hv0.1, hv0.2] <;> ring
        · rw [mul_zero]; exact zero_mem _
      · rcases mem_grading_cases hv with ⟨rfl, hv0⟩ | ⟨rfl, hv0⟩ | rfl
        · show u * v ∈ grading 1 1
          rw [grading_self one_ne_zero]
          refine mem_S1_iff.mpr ⟨?_, ?_⟩ <;>
            simp only [mul_def, hu0.1, hu0.2, hv0.1, hv0.2] <;> ring
        · rw [grading_other two_ne_zero (by decide)]
          refine (Submodule.mem_bot ℚ).mpr (Sw.ext ?_ ?_ ?_ ?_) <;>
            simp only [mul_def, zero_def, hu0.1, hu0.2, hv0.1, hv0.2] <;> ring
        · rw [mul_zero]; exact zero_mem _
      · rw [zero_mul]; exact zero_mem _ }

theorem grading_le (n : ℕ) : grading 1 n ≤ coradicalFiltration ℚ Sw n := by
  cases n with
  | zero => rw [grading_zero, coradicalFiltration_zero]
  | succ n => rw [coradicalFiltration_succ]; exact le_top

/-- `d ↦ d + C_{n-1}`. -/
def canon (n : ℕ) : grading 1 n →ₗ[ℚ] AssociatedGradedPiece ℚ Sw n :=
  Submodule.mkQ _ ∘ₗ Submodule.inclusion (grading_le n)

theorem canon_apply (n : ℕ) (d : grading 1 n) :
    canon n d = Submodule.Quotient.mk ⟨d, grading_le n d.2⟩ := rfl

theorem canon_bijective (n : ℕ) : Function.Bijective (canon n) := by
  rcases n with _ | _ | n
  · refine ⟨(injective_iff_map_eq_zero _).mpr fun d hd => ?_, fun q => ?_⟩
    · rw [canon_apply, Submodule.Quotient.mk_eq_zero] at hd
      have h : (d : Sw) ∈ (⊥ : Submodule ℚ Sw) := hd
      exact Subtype.ext ((Submodule.mem_bot ℚ).mp h)
    · induction q using Submodule.Quotient.induction_on with | H y => ?_
      have hy : (y : Sw) ∈ grading 1 0 := by
        rw [grading_zero, ← coradicalFiltration_zero]; exact y.2
      exact ⟨⟨y, hy⟩, rfl⟩
  · refine ⟨(injective_iff_map_eq_zero _).mpr fun d hd => ?_, fun q => ?_⟩
    · rw [canon_apply, Submodule.Quotient.mk_eq_zero] at hd
      have h0 : (d : Sw) ∈ coradicalFiltration ℚ Sw 0 := hd
      rw [coradicalFiltration_zero] at h0
      have h1 : (d : Sw) ∈ S1 := grading_self one_ne_zero ▸ d.2
      exact Subtype.ext (Sw.ext h1.1 h1.2 h0.1 h0.2)
    · induction q using Submodule.Quotient.induction_on with | H y => ?_
      have hy : proj1 (y : Sw) ∈ grading 1 1 := proj1_mem 1 y
      refine ⟨⟨_, hy⟩, ?_⟩
      rw [canon_apply, Submodule.Quotient.eq]
      show proj1 (y : Sw) - y ∈ coradicalFiltration ℚ Sw 0
      rw [coradicalFiltration_zero]
      exact ⟨sub_self (y : Sw).c, sub_self (y : Sw).d⟩
  · refine ⟨(injective_iff_map_eq_zero _).mpr fun d _ => ?_, fun q => ?_⟩
    · exact Subtype.ext ((Submodule.mem_bot ℚ).mp
        (grading_other (m := 1) (n := n + 2) (by omega) (by omega) ▸ d.2))
    · induction q using Submodule.Quotient.induction_on with | H y => ?_
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
      show (y : Sw) ∈ coradicalFiltration ℚ Sw (n + 1)
      rw [coradicalFiltration_succ]
      exact Submodule.mem_top

/-- The identification `eₙ : A(n) ≃ gr A(n)`, `d ↦ d + A_{n-1}`. -/
def swEquiv (n : ℕ) : grading 1 n ≃ₗ[ℚ] AssociatedGradedPiece ℚ Sw n :=
  LinearEquiv.ofBijective (canon n) (canon_bijective n)

end Sw

/-- Any lift `ψ` of `gradedEquiv φ` is `φ`. -/
theorem eq_of_isLiftingSection {φ : A2 ≃ₗ[ℚ] A2} {ψ : A2 →ₗ[ℚ] A2}
    (h : IsLiftingSection triv (gradedEquiv φ) ψ) (x : A2) : ψ x = φ x := by
  have hx : x ∈ triv 0 := triv_zero ▸ Submodule.mem_top
  have h0 := h.mk_eq 0 ⟨x, hx⟩
  rw [gradedEquiv_zero, Submodule.Quotient.eq, comap_pred_zero, Submodule.mem_bot] at h0
  exact sub_eq_zero.mp (congrArg Subtype.val h0)

/-- A comultiplicative, counital automorphism `φ` lifts `gradedEquiv φ`. -/
theorem isLiftingSection_of_comul {φ : A2 ≃ₗ[ℚ] A2}
    (hΔ : ∀ x, comul (R := ℚ) (φ x) = TensorProduct.map (φ : A2 →ₗ[ℚ] A2) φ (comul (R := ℚ) x))
    (hε : ∀ x, counit (R := ℚ) (φ x) = counit (R := ℚ) x) :
    IsLiftingSection triv (gradedEquiv φ) φ where
  mem _ _ _ := by rw [coradicalFiltration_A2]; exact Submodule.mem_top
  mk_eq n d := by
    cases n with
    | zero => rfl
    | succ n => exact Subsingleton.elim _ _
  comul_sub_mem n d hd := by
    cases n with
    | zero => rw [LinearEquiv.coe_coe, hΔ, sub_self]; exact Submodule.zero_mem _
    | succ n =>
      rw [triv_eq_zero n.succ_ne_zero hd, map_zero, map_zero, map_zero, sub_zero]
      exact Submodule.zero_mem _
  counit_eq d _ := hε d

/-- Translation by the generator, `x ↦ x * T`. -/
def shift : A2 ≃ₗ[ℚ] A2 :=
  LinearEquiv.ofInvolutive (LinearMap.mulRight ℚ gen) fun x => by
    simp only [LinearMap.mulRight_apply, mul_assoc, gen_mul_gen, mul_one]

/-- The reflection `x ↦ 2ε(x)·1 - x`. -/
def reflectMap : A2 →ₗ[ℚ] A2 :=
  LinearMap.smulRight ((2 : ℚ) • counit) 1 - LinearMap.id

theorem reflectMap_apply (x : A2) :
    reflectMap x = (2 * counit (R := ℚ) x) • (1 : A2) - x :=
  rfl

theorem counit_reflectMap (x : A2) : counit (R := ℚ) (reflectMap x) = counit (R := ℚ) x := by
  rw [reflectMap_apply, map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]; ring

/-- The reflection `x ↦ 2ε(x)·1 - x`, an involution preserving `ε`. -/
def reflect : A2 ≃ₗ[ℚ] A2 :=
  LinearEquiv.ofInvolutive reflectMap fun x => by
    rw [reflectMap_apply, counit_reflectMap, reflectMap_apply, sub_sub_cancel]

theorem gen_ne_one : gen ≠ 1 := by
  intro h
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_inj] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 (by decide)
  · exact one_ne_zero h1

/-- The identity identifies `gr ℚ[ℤ/2]` with the trivially graded `ℚ[ℤ/2]` as
coalgebras. -/
theorem isLiftingSection_refl :
    IsLiftingSection triv (gradedEquiv (LinearEquiv.refl ℚ A2)) (LinearEquiv.refl ℚ A2) :=
  isLiftingSection_of_comul (fun x => by
    simp only [LinearEquiv.refl_apply, LinearEquiv.refl_toLinearMap, map_id, LinearMap.id_coe,
      id_eq])
    (fun x => rfl)

/-- `ℚ[ℤ/2]` is a lifting of itself, trivially graded. -/
def groupAlgebraLifting : Coalgebra.Lifting triv A2 where
  equiv := gradedEquiv (LinearEquiv.refl ℚ A2)
  exists_isLiftingSection := ⟨_, isLiftingSection_refl⟩

/-- The translation `x ↦ x * T`, a coalgebra automorphism, also identifies `gr ℚ[ℤ/2]` with
`ℚ[ℤ/2]` as coalgebras. -/
theorem isLiftingSection_shift : IsLiftingSection triv (gradedEquiv shift) shift := by
  have hT : IsGroupLikeElem ℚ gen := AddMonoidAlgebra.isGroupLikeElem_single_one _
  refine isLiftingSection_of_comul (fun x => ?_) (fun x => ?_)
  · change comul (R := ℚ) (x * gen) = TensorProduct.map (LinearMap.mulRight ℚ gen)
      (LinearMap.mulRight ℚ gen) (comul (R := ℚ) x)
    rw [Bialgebra.comul_mul, hT.comul_eq_tmul_self]
    induction comul (R := ℚ) x using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mulRight_apply]
    | add s t hs ht => rw [add_mul, map_add, hs, ht]
  · change counit (R := ℚ) (x * gen) = _
    rw [Bialgebra.counit_mul, hT.counit_eq_one, mul_one]

/-- Non-instance: the counit-preserving reflection `x ↦ 2ε(x)·1 - x` does not identify
`gr ℚ[ℤ/2]` with `ℚ[ℤ/2]` as coalgebras: no lift of it is comultiplicative. -/
theorem not_isLiftingSection_reflect (ψ : A2 →ₗ[ℚ] A2) :
    ¬ IsLiftingSection triv (gradedEquiv reflect) ψ := by
  intro h
  have hT : IsGroupLikeElem ℚ gen := AddMonoidAlgebra.isGroupLikeElem_single_one _
  have hmem : gen ∈ triv 0 := triv_zero ▸ Submodule.mem_top
  have hψ : ∀ x, ψ x = reflectMap x := eq_of_isLiftingSection h
  have hΔ := eq_zero_of_mem_lower_zero (h.comul_sub_mem 0 gen hmem)
  rw [sub_eq_zero, hT.comul_eq_tmul_self, TensorProduct.map_tmul, hψ, reflectMap_apply,
    hT.counit_eq_one, map_sub, map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    hT.comul_eq_tmul_self] at hΔ
  have h2 := congrArg (LinearMap.mul' ℚ A2) hΔ
  simp only [map_sub, map_smul, LinearMap.mul'_apply, mul_one] at h2
  rw [← Algebra.algebraMap_eq_smul_one, gen_mul_gen] at h2
  have key : algebraMap ℚ A2 4 * (1 - gen) = 0 := by
    simp only [map_ofNat] at h2 ⊢
    linear_combination -h2 - gen_mul_gen
  rw [← Algebra.smul_def, smul_eq_zero, sub_eq_zero] at key
  rcases key with h4 | h1
  · norm_num at h4
  · exact gen_ne_one h1.symm

/-- Non-instance (structure form): no coalgebra lifting of `ℚ[ℤ/2]` by itself has the reflection
as its identification. -/
theorem coalgebraLifting_reflect_false (L : Coalgebra.Lifting triv A2)
    (hL : L.equiv = gradedEquiv reflect) : False := by
  obtain ⟨ψ, hψ⟩ := L.exists_isLiftingSection
  rw [hL] at hψ
  exact not_isLiftingSection_reflect ψ hψ

/-- `ℚ[ℤ/2]` is a lifting of itself as a Hopf algebra, trivially graded. -/
def groupAlgebraHopfLifting : HopfAlgebra.Lifting triv A2 where
  equiv := gradedEquiv (LinearEquiv.refl ℚ A2)
  isPointed := isPointed_A2
  exists_section := ⟨LinearMap.id, isLiftingSection_refl, rfl, fun i j a _ b _ => by
    rw [LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply, sub_self]
    exact Submodule.zero_mem _⟩

/-- Non-instance: the translation `x ↦ x * T` identifies `gr ℚ[ℤ/2]` with `ℚ[ℤ/2]` as coalgebras
(`isLiftingSection_shift`) but not as algebras (it sends `1` to `T`): it is the identification of
no Hopf lifting. -/
theorem hopfLifting_shift_false (L : HopfAlgebra.Lifting triv A2)
    (hL : L.equiv = gradedEquiv shift) : False := by
  obtain ⟨ψ, hψ, h1, -⟩ := L.exists_section
  rw [hL] at hψ
  rw [eq_of_isLiftingSection hψ] at h1
  change 1 * gen = 1 at h1
  exact gen_ne_one ((one_mul gen).symm.trans h1)

namespace Sw

theorem isLiftingSection_of {ψ : Sw →ₗ[ℚ] Sw} (h0 : ∀ u ∈ S0, ψ u = u)
    (hδ : ∀ u, ψ u - u ∈ S0)
    (hΔ : ∀ u ∈ S1, comul (R := ℚ) (ψ u) - TensorProduct.map ψ ψ (comul (R := ℚ) u) ∈
      Submodule.map₂ (TensorProduct.mk ℚ Sw Sw) S0 S0) :
    IsLiftingSection (grading 1) swEquiv ψ where
  mem n d hd := by
    cases n with
    | zero =>
      rw [grading_zero] at hd
      rw [coradicalFiltration_zero, h0 d hd]
      exact hd
    | succ n => rw [coradicalFiltration_succ]; exact Submodule.mem_top
  mk_eq n d := by
    rw [show swEquiv n d = canon n d from rfl, canon_apply, Submodule.Quotient.eq]
    show ψ d - d ∈ coradicalFiltrationPred ℚ Sw n
    rcases n with _ | _ | n
    · have hd : (d : Sw) ∈ S0 := grading_zero 1 ▸ d.2
      rw [h0 _ hd, sub_self]
      exact zero_mem _
    · show _ ∈ coradicalFiltration ℚ Sw 0
      rw [coradicalFiltration_zero]
      exact hδ _
    · show _ ∈ coradicalFiltration ℚ Sw (n + 1)
      rw [coradicalFiltration_succ]
      exact Submodule.mem_top
  comul_sub_mem n d hd := by
    rcases mem_grading_cases hd with ⟨rfl, hd0⟩ | ⟨rfl, hd0⟩ | rfl
    · rw [eq_of_mem_S0 hd0]
      simp only [map_add, map_smul, h0 1 one_mem_S0, h0 G G_mem_S0, comul_one', comul_G,
        TensorProduct.map_tmul, sub_self]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem ((0, 0) : ℕ × ℕ) (Submodule.mem_iSup_of_mem rfl ?_)
      rw [coradicalFiltration_zero]
      exact hΔ d hd0
    · rw [map_zero, map_zero, map_zero, sub_zero]
      exact zero_mem _
  counit_eq d hd := by
    rw [grading_zero] at hd
    rw [h0 d hd]

/-- The coalgebra lift `x ↦ x + 1` (fixing `1`, `g`, `gx`). -/
def coLift : Sw →ₗ[ℚ] Sw where
  toFun u := ⟨u.a + u.c, u.b, u.c, u.d⟩
  map_add' u v := by ext <;> simp only [add_def] <;> ring
  map_smul' r u := by ext <;> simp only [smul_def, RingHom.id_apply] <;> ring

/-- The Hopf lift `x ↦ x + (1 - g)`, `gx ↦ gx + (g - 1)` (fixing `1`, `g`). -/
def hopfLift : Sw →ₗ[ℚ] Sw where
  toFun u := ⟨u.a + (u.c - u.d), u.b - (u.c - u.d), u.c, u.d⟩
  map_add' u v := by ext <;> simp only [add_def] <;> ring
  map_smul' r u := by ext <;> simp only [smul_def, RingHom.id_apply] <;> ring

theorem coLift_apply (u : Sw) : coLift u = ⟨u.a + u.c, u.b, u.c, u.d⟩ := rfl

theorem hopfLift_apply (u : Sw) :
    hopfLift u = ⟨u.a + (u.c - u.d), u.b - (u.c - u.d), u.c, u.d⟩ := rfl

theorem coLift_one : coLift 1 = 1 := by
  ext <;> simp only [coLift_apply, one_def] <;> ring
theorem coLift_G : coLift G = G := by
  ext <;> simp only [coLift_apply, G] <;> ring
theorem coLift_X : coLift X = X + 1 := by
  ext <;> simp only [coLift_apply, X, one_def, add_def] <;> ring
theorem coLift_GX : coLift GX = GX := by
  ext <;> simp only [coLift_apply, GX] <;> ring

theorem hopfLift_one : hopfLift 1 = 1 := by
  ext <;> simp only [hopfLift_apply, one_def] <;> ring
theorem hopfLift_G : hopfLift G = G := by
  ext <;> simp only [hopfLift_apply, G] <;> ring
theorem hopfLift_X : hopfLift X = X + (1 - G) := by
  ext <;> simp only [hopfLift_apply, X, G, one_def, add_def, sub_def] <;> ring
theorem hopfLift_GX : hopfLift GX = GX + (G - 1) := by
  ext <;> simp only [hopfLift_apply, GX, G, one_def, add_def, sub_def] <;> ring

theorem hopfLift_of_mem_S0 {u : Sw} (hu : u ∈ S0) : hopfLift u = u := by
  ext <;> simp only [hopfLift_apply, hu.1, hu.2] <;> ring

/-- `Δ(ψ u) - (ψ ⊗ ψ)(Δ u) = -u_c · g ⊗ 1` for the coalgebra lift `ψ = coLift` and `u ∈ A(1)`. -/
theorem comul_coLift_sub {u : Sw} (hu : u ∈ S1) :
    comul (R := ℚ) (coLift u) - TensorProduct.map coLift coLift (comul (R := ℚ) u) =
      (-u.c) • (G ⊗ₜ[ℚ] (1 : Sw)) := by
  obtain ⟨c, d, rfl⟩ : ∃ c d : ℚ, u = c • X + d • GX := ⟨u.c, u.d, eq_of_mem_S1 hu⟩
  have hc : (c • X + d • GX).c = c := by
    simp only [add_def, smul_def, X, GX]; ring
  rw [hc]
  simp only [map_add, map_smul, coLift_X, coLift_GX, coLift_one, coLift_G, comul_X, comul_GX,
    comul_one', TensorProduct.map_tmul, add_tmul, tmul_add]
  module

theorem comul_hopfLift_sub {u : Sw} (hu : u ∈ S1) :
    comul (R := ℚ) (hopfLift u) - TensorProduct.map hopfLift hopfLift (comul (R := ℚ) u) = 0 := by
  obtain ⟨c, d, rfl⟩ : ∃ c d : ℚ, u = c • X + d • GX := ⟨u.c, u.d, eq_of_mem_S1 hu⟩
  simp only [map_add, map_smul, map_sub, hopfLift_X, hopfLift_GX, hopfLift_one, hopfLift_G,
    comul_X, comul_GX, comul_one', comul_G, TensorProduct.map_tmul, add_tmul, tmul_add,
    sub_tmul, tmul_sub]
  module

end Sw

open Sw in
/-- The lift `x ↦ x + 1` of the identification `gr A = A` of Sweedler's algebra (`x`, `gx`
in degree `1`) is a lifting section: it intertwines `Δ` only modulo `C₀ ⊗ C₀`. -/
theorem isLiftingSection_coLift : IsLiftingSection (grading 1) swEquiv coLift := by
  refine isLiftingSection_of (fun u hu => ?_) (fun u => ⟨?_, ?_⟩) (fun u hu => ?_)
  · ext <;> simp only [coLift_apply, hu.1, hu.2] <;> ring
  · simp only [coLift_apply, sub_def]; ring
  · simp only [coLift_apply, sub_def]; ring
  · rw [comul_coLift_sub hu]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _ G_mem_S0 one_mem_S0)

open Sw in
/-- The lift `x ↦ x + 1` is not comultiplicative on the nose: `Δ(ψ x) ≠ (ψ ⊗ ψ)(Δ x)`. -/
theorem comul_coLift_X_ne :
    comul (R := ℚ) (coLift X) ≠ TensorProduct.map coLift coLift (comul (R := ℚ) X) := by
  intro h
  have key := comul_coLift_sub X_mem_S1
  rw [h, sub_self] at key
  have h2 := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map
    (⟨⟨Sw.b, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Sw →ₗ[ℚ] ℚ)
    (⟨⟨Sw.a, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Sw →ₗ[ℚ] ℚ)) key
  simp only [map_zero, neg_smul, LinearMap.comp_apply, map_neg, map_smul, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul] at h2
  have h3 : (0 : ℚ) = -(1 * (1 * 1)) := h2
  norm_num at h3

/-- `x ↦ x` placed in degree `2`: Sweedler's algebra, as a coalgebra, is not a lifting of itself
graded with `x`, `gx` in degree `2` (its `gr(1) = C₁/C₀` is nonzero, that grading's degree `1` is
`0`). -/
theorem isEmpty_lifting_degreeTwo : IsEmpty (Coalgebra.Lifting (Sw.grading 2) Sw) := by
  refine ⟨fun L => ?_⟩
  have hX : Sw.X ∈ coradicalFiltration ℚ Sw 1 := by
    rw [Sw.coradicalFiltration_one]; exact Submodule.mem_top
  have hsub : ∀ y : Sw.grading 2 1, y = 0 := fun y =>
    Subtype.ext ((Submodule.mem_bot ℚ).mp (Sw.grading_other (m := 2) one_ne_zero (by decide) ▸ y.2))
  have h := (L.equiv 1).apply_symm_apply (Submodule.Quotient.mk ⟨Sw.X, hX⟩)
  rw [hsub ((L.equiv 1).symm _), map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at h
  have h0 : Sw.X ∈ coradicalFiltration ℚ Sw 0 := h
  rw [Sw.coradicalFiltration_zero] at h0
  exact one_ne_zero h0.1

/-- Sweedler's algebra, `x`, `gx` in degree `1`, is a lifting of itself as a coalgebra. -/
def sweedlerLifting : Coalgebra.Lifting (Sw.grading 1) Sw where
  equiv := Sw.swEquiv
  exists_isLiftingSection := ⟨_, isLiftingSection_coLift⟩

open Sw in
/-- The lift `x ↦ x + (1 - g)`, `gx ↦ gx + (g - 1)` of `gr A = A` for Sweedler's algebra is
a Hopf lifting section (comultiplicative, unital, multiplicative modulo `A_{i+j-1}`), although it
is not multiplicative: `ψ(x)ψ(x) = 2x + 2(1 - g) ≠ 0 = ψ(x²)`. -/
theorem hopfLift_isSection :
    (IsLiftingSection (grading 1) swEquiv hopfLift ∧ hopfLift 1 = 1 ∧
      ∀ i j, ∀ a ∈ grading 1 i, ∀ b ∈ grading 1 j,
        hopfLift (a * b) - hopfLift a * hopfLift b ∈ coradicalFiltrationPred ℚ Sw (i + j)) ∧
      hopfLift X * hopfLift X ≠ hopfLift (X * X) := by
  refine ⟨⟨?_, hopfLift_one, fun i j a ha b hb => ?_⟩, fun h => ?_⟩
  · refine isLiftingSection_of (fun u hu => hopfLift_of_mem_S0 hu) (fun u => ⟨?_, ?_⟩)
      (fun u hu => ?_)
    · simp only [hopfLift_apply, sub_def]; ring
    · simp only [hopfLift_apply, sub_def]; ring
    · rw [comul_hopfLift_sub hu]; exact zero_mem _
  · rcases mem_grading_cases ha with ⟨rfl, ha0⟩ | ⟨rfl, ha0⟩ | rfl
    · rcases mem_grading_cases hb with ⟨rfl, hb0⟩ | ⟨rfl, hb0⟩ | rfl
      · have hab : a * b ∈ S0 := by
          refine mem_S0_iff.mpr ⟨?_, ?_⟩ <;>
            simp only [mul_def, ha0.1, ha0.2, hb0.1, hb0.2] <;> ring
        rw [hopfLift_of_mem_S0 hab, hopfLift_of_mem_S0 ha0, hopfLift_of_mem_S0 hb0, sub_self]
        exact zero_mem _
      · show _ ∈ coradicalFiltration ℚ Sw 0
        rw [coradicalFiltration_zero]
        refine mem_S0_iff.mpr ⟨?_, ?_⟩ <;>
          simp only [sub_def, mul_def, hopfLift_apply, ha0.1, ha0.2, hb0.1, hb0.2] <;> ring
      · rw [mul_zero, map_zero, mul_zero, sub_zero]; exact zero_mem _
    · rcases mem_grading_cases hb with ⟨rfl, hb0⟩ | ⟨rfl, hb0⟩ | rfl
      · show _ ∈ coradicalFiltration ℚ Sw 0
        rw [coradicalFiltration_zero]
        refine mem_S0_iff.mpr ⟨?_, ?_⟩ <;>
          simp only [sub_def, mul_def, hopfLift_apply, ha0.1, ha0.2, hb0.1, hb0.2] <;> ring
      · show _ ∈ coradicalFiltration ℚ Sw (0 + 1)
        rw [coradicalFiltration_succ]
        exact Submodule.mem_top
      · rw [mul_zero, map_zero, mul_zero, sub_zero]; exact zero_mem _
    · rw [zero_mul, map_zero, zero_mul, sub_zero]; exact zero_mem _
  · rw [X_mul_X, map_zero] at h
    have h2 := congrArg Sw.c h
    simp only [mul_def, hopfLift_apply, X, zero_def] at h2
    linarith

/-- Sweedler's algebra, `x`, `gx` in degree `1`, is a lifting of itself as a Hopf algebra, through
the non-multiplicative lift `hopfLift`. -/
def sweedlerHopfLifting : HopfAlgebra.Lifting (Sw.grading 1) Sw where
  equiv := Sw.swEquiv
  isPointed := Sw.isPointed
  exists_section := ⟨_, hopfLift_isSection.1⟩

/-- Agreement with the source (Andruskiewitsch–Schneider, Definition 1.13, p. 14, which defines
when a graded coalgebra is coradically graded in terms of its coradical filtration): a graded
coalgebra `C = ⨁ₙ C(n)` is coradically graded exactly when, for every `n`, the `n`-th term of
its coradical filtration is the sum of the parts `C(m)`, `m ≤ n`.
Catalogue: qt-def-coradically-graded-coalgebra. -/
theorem isCoradicallyGraded_iff_agreement {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] (𝒞 : ℕ → Submodule k C) [GradedCoalgebra 𝒞] :
    IsCoradicallyGraded 𝒞 ↔ ∀ n, coradicalFiltration k C n = ⨆ m ≤ n, 𝒞 m :=
  ⟨fun h => h.coradicalFiltration_eq, fun h => ⟨h⟩⟩

/-- Sweedler's algebra with `1, g` in degree `0` and `x, gx` in degree `1` is coradically graded:
`C₀ = ℚ·1 ⊕ ℚ·g = C(0)` and `C_n = Sw = C(0) ⊕ C(1)` for every `n ≥ 1`.
Catalogue: qt-def-coradically-graded-coalgebra. -/
theorem sweedler_isCoradicallyGraded : IsCoradicallyGraded (Sw.grading 1) := by
  refine (isCoradicallyGraded_iff_agreement _).mpr fun n => ?_
  cases n with
  | zero =>
    rw [Sw.coradicalFiltration_zero]
    refine le_antisymm (le_iSup₂_of_le 0 le_rfl (Sw.grading_zero 1).ge) (iSup₂_le fun m hm => ?_)
    obtain rfl : m = 0 := by omega
    exact (Sw.grading_zero 1).le
  | succ n =>
    rw [Sw.coradicalFiltration_succ]
    have h0 : Sw.grading 1 0 ≤ ⨆ m ≤ n + 1, Sw.grading 1 m :=
      le_iSup₂_of_le 0 (Nat.zero_le (n + 1)) le_rfl
    have h1 : Sw.grading 1 1 ≤ ⨆ m ≤ n + 1, Sw.grading 1 m :=
      le_iSup₂_of_le 1 (Nat.le_add_left 1 n) le_rfl
    rw [Sw.grading_zero] at h0
    rw [Sw.grading_self one_ne_zero] at h1
    refine (eq_top_iff.mpr fun u _ => ?_).symm
    rw [(Sw.eq_basis u).trans (add_assoc _ _ _)]
    exact add_mem
      (h0 (add_mem (Submodule.smul_mem _ _ Sw.one_mem_S0) (Submodule.smul_mem _ _ Sw.G_mem_S0)))
      (h1 (add_mem (Submodule.smul_mem _ _ Sw.X_mem_S1) (Submodule.smul_mem _ _ Sw.GX_mem_S1)))

/-- Sweedler's algebra with `x, gx` placed in degree `2` is not coradically graded: its `C₁` is all
of `Sw`, while `C(0) ⊕ C(1) = ℚ·1 ⊕ ℚ·g`.
Catalogue: qt-def-coradically-graded-coalgebra. -/
theorem not_isCoradicallyGraded_grading_two : ¬ IsCoradicallyGraded (Sw.grading 2) := by
  intro h
  have h1 : (⊤ : Submodule ℚ Sw) = ⨆ m ≤ 1, Sw.grading 2 m :=
    Sw.coradicalFiltration_one.symm.trans ((isCoradicallyGraded_iff_agreement _).mp h 1)
  have hle : (⨆ m ≤ 1, Sw.grading 2 m) ≤ Sw.S0 := by
    refine iSup₂_le fun m hm => ?_
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · exact (Sw.grading_zero 2).le
    · rw [Sw.grading_other (m := 2) one_ne_zero (by decide)]
      exact bot_le
  have hX : Sw.X ∈ Sw.S0 := hle (h1.le Submodule.mem_top)
  exact one_ne_zero hX.1

end CoradicalLiftingSanity
